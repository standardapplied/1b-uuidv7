---------------------------- MODULE SailCombiner ----------------------------
(*
 * Bounded TLA+ model of SAIL's Publication-Array Flat-Combining UUIDv7 protocol
 * (com.standardapplied.uuidv7.entries.sail_aes_combiner.SailAesCombinerFactory).
 *
 * Models the three-state slot lifecycle (Free -> Waiting -> Done -> Free),
 * uncontended fast path, contended publication, and SEPARATED scan vs unlock
 * steps so waiter takeover (when a waiter publishes after the combiner scans
 * empty and before unlock) AND multi-waiter batching (in 3-thread config) are
 * both genuinely reachable and exhaustively verified.
 *
 * Scope note: Models sequential consistency with bounded threads/calls, scaled
 * bit widths, and one permanently assigned publication slot per thread; it does
 * not model cross-thread reuse of the Java 64-slot pool, JVM weak-memory
 * reordering, or unexpected runtime exceptions from clock/cipher providers.
 *)
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS
    Threads,
    MaxCallsPerThread,
    MaxTs,
    CntHiBits,
    CntLoBits,
    RandBits

CntBits == CntHiBits + CntLoBits
MaxCnt  == (2 ^ CntBits) - 1
SeedMax == (2 ^ (CntBits - 1)) - 1
MaxRand == (2 ^ RandBits) - 1

VerShift    == CntHiBits
TsShift     == CntHiBits + 4
CntLoShift  == RandBits
VarShift    == RandBits + CntLoBits
MaxMsbBound == (MaxTs + 1) * (2 ^ TsShift)
MaxLsbBound == 4 * (2 ^ VarShift)
Version7    == 7
Variant10   == 2

CallIds == Threads \X (1..MaxCallsPerThread)

VARIABLES
    lock,           \* 0 = free, or owning thread id \in Threads
    batch,          \* Subset of Threads snapshotted by current combiner pass
    batchClock,     \* Single clock reading (0..MaxTs+1) shared by current batch
    lastTs,         \* Shared logical timestamp: -1..MaxTs
    counter,        \* Shared monotonic counter: 0..MaxCnt
    pc,             \* Per-thread program counter
    callNum,        \* Per-thread invocation counter
    reqState,       \* Per-thread publication slot: "Free" | "Waiting" | "Done"
    reqError,       \* Per-thread error code: "None" | "Clock" | "Exhausted"
    slotTs,         \* Per-thread assigned timestamp
    slotCnt,        \* Per-thread assigned counter
    completed,      \* Completed CallIds
    exhausted,      \* Exhausted CallIds
    rejected,       \* Out-of-range clock CallIds
    hbBefore,       \* Real-time happens-before predecessors at Invoke
    resTs,
    resCnt,
    resMsb,
    resLsb

vars == <<lock, batch, batchClock, lastTs, counter, pc, callNum, reqState,
          reqError, slotTs, slotCnt, completed, exhausted, rejected, hbBefore,
          resTs, resCnt, resMsb, resLsb>>

PackMsb(ts, cnt) ==
    (ts * (2 ^ TsShift)) + (Version7 * (2 ^ VerShift)) + (cnt \div (2 ^ CntLoBits))

PackLsb(cnt, randLow) ==
    (Variant10 * (2 ^ VarShift)) + ((cnt % (2 ^ CntLoBits)) * (2 ^ CntLoShift)) + randLow

UuidLt(msbA, lsbA, msbB, lsbB) ==
    (msbA < msbB) \/ (msbA = msbB /\ lsbA < lsbB)

SlotLt(tsA, cntA, tsB, cntB) ==
    (tsA < tsB) \/ (tsA = tsB /\ cntA < cntB)

-----------------------------------------------------------------------------

Init ==
    /\ lock       = 0
    /\ batch      = {}
    /\ batchClock = 0
    /\ lastTs     = -1
    /\ counter    = 0
    /\ pc         = [t \in Threads |-> "Idle"]
    /\ callNum    = [t \in Threads |-> 0]
    /\ reqState   = [t \in Threads |-> "Free"]
    /\ reqError   = [t \in Threads |-> "None"]
    /\ slotTs     = [t \in Threads |-> 0]
    /\ slotCnt    = [t \in Threads |-> 0]
    /\ completed  = {}
    /\ exhausted  = {}
    /\ rejected   = {}
    /\ hbBefore   = [c \in CallIds |-> {}]
    /\ resTs      = [c \in CallIds |-> 0]
    /\ resCnt     = [c \in CallIds |-> 0]
    /\ resMsb     = [c \in CallIds |-> 0]
    /\ resLsb     = [c \in CallIds |-> 0]

Invoke(t) ==
    /\ pc[t] = "Idle"
    /\ callNum[t] < MaxCallsPerThread
    /\ LET cid == <<t, callNum[t] + 1>>
       IN /\ callNum'  = [callNum  EXCEPT ![t] = @ + 1]
          /\ pc'       = [pc       EXCEPT ![t] = "TryLock"]
          /\ hbBefore' = [hbBefore EXCEPT ![cid] = completed]
    /\ UNCHANGED <<lock, batch, batchClock, lastTs, counter, reqState, reqError,
                   slotTs, slotCnt, completed, exhausted, rejected,
                   resTs, resCnt, resMsb, resLsb>>

\* Uncontended CAS fast path OR claim reusable slot (Free -> Waiting)
TryLock(t) ==
    /\ pc[t] = "TryLock"
    /\ \/ /\ lock = 0
          /\ lock' = t
          /\ pc'   = [pc EXCEPT ![t] = "FastAlloc"]
          /\ UNCHANGED <<reqState>>
       \/ /\ lock # 0
          /\ reqState[t] = "Free"
          /\ reqState' = [reqState EXCEPT ![t] = "Waiting"]
          /\ pc'       = [pc       EXCEPT ![t] = "WaitSpin"]
          /\ UNCHANGED <<lock>>
    /\ UNCHANGED <<batch, batchClock, lastTs, counter, callNum, reqError,
                   slotTs, slotCnt, completed, exhausted, rejected, hbBefore,
                   resTs, resCnt, resMsb, resLsb>>

\* Fast-path holder reads clock once and allocates its own slot, then scans peers
FastAlloc(t) ==
    /\ pc[t] = "FastAlloc"
    /\ lock = t
    /\ \E rawNow \in (-1)..(MaxTs + 1):
         IF rawNow > MaxTs THEN
            /\ reqError' = [reqError EXCEPT ![t] = "Clock"]
            /\ UNCHANGED <<lastTs, counter, slotTs, slotCnt>>
         ELSE
            LET now == IF rawNow < 0 THEN 0 ELSE rawNow
            IN \/ /\ now > lastTs
                  /\ \E seed \in 0..SeedMax:
                       /\ lastTs'   = now
                       /\ counter'  = seed
                       /\ slotTs'   = [slotTs   EXCEPT ![t] = now]
                       /\ slotCnt'  = [slotCnt  EXCEPT ![t] = seed]
                       /\ reqError' = [reqError EXCEPT ![t] = "None"]
               \/ /\ now <= lastTs
                  /\ counter < MaxCnt
                  /\ counter'  = counter + 1
                  /\ slotTs'   = [slotTs   EXCEPT ![t] = lastTs]
                  /\ slotCnt'  = [slotCnt  EXCEPT ![t] = counter + 1]
                  /\ reqError' = [reqError EXCEPT ![t] = "None"]
                  /\ UNCHANGED <<lastTs>>
               \/ /\ now <= lastTs
                  /\ counter = MaxCnt
                  /\ lastTs < MaxTs
                  /\ \E seed \in 0..SeedMax:
                       /\ lastTs'   = lastTs + 1
                       /\ counter'  = seed
                       /\ slotTs'   = [slotTs   EXCEPT ![t] = lastTs + 1]
                       /\ slotCnt'  = [slotCnt  EXCEPT ![t] = seed]
                       /\ reqError' = [reqError EXCEPT ![t] = "None"]
               \/ /\ now <= lastTs
                  /\ counter = MaxCnt
                  /\ lastTs = MaxTs
                  /\ reqError' = [reqError EXCEPT ![t] = "Exhausted"]
                  /\ UNCHANGED <<lastTs, counter, slotTs, slotCnt>>
    /\ pc' = [pc EXCEPT ![t] = "CombineScan"]
    /\ UNCHANGED <<lock, batch, batchClock, callNum, reqState,
                   completed, exhausted, rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Phase 1 & 2: Snapshot currently WAITING peers; if empty, step to ReleaseLock (separate action!)
\* Splitting CombineScan and ReleaseLock allows another thread to publish Waiting in the window
\* between scan and unlock, genuinely exercising WaitSpin lock takeover!
CombineScan(t) ==
    /\ pc[t] = "CombineScan"
    /\ lock = t
    /\ batch = {}
    /\ LET waiting == {w \in Threads : reqState[w] = "Waiting"}
       IN IF waiting = {} THEN
             /\ pc' = [pc EXCEPT ![t] = "ReleaseLock"]
             /\ UNCHANGED <<batch, batchClock>>
          ELSE
             \E rawNow \in (-1)..(MaxTs + 1):
               /\ batch'      = waiting
               /\ batchClock' = IF rawNow < 0 THEN 0 ELSE rawNow
               /\ pc'         = [pc EXCEPT ![t] = "CombineServe"]
    /\ UNCHANGED <<lock, lastTs, counter, callNum, reqState, reqError, slotTs, slotCnt,
                   completed, exhausted, rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Separate unlock step (allows interleaving with new waiters between scan and release!)
ReleaseLock(t) ==
    /\ pc[t] = "ReleaseLock"
    /\ lock = t
    /\ batch = {}
    /\ lock' = 0
    /\ pc'   = [pc EXCEPT ![t] = IF reqState[t] = "Free" THEN "Finish" ELSE "WaitSpin"]
    /\ UNCHANGED <<batch, batchClock, lastTs, counter, callNum, reqState, reqError,
                   slotTs, slotCnt, completed, exhausted, rejected, hbBefore,
                   resTs, resCnt, resMsb, resLsb>>

\* Phase 3: Commit slot to (lastTs, counter) AND wake waiter `w` (Waiting -> Done)
CombineServe(t) ==
    /\ pc[t] = "CombineServe"
    /\ lock = t
    /\ batch # {}
    /\ \E w \in batch:
         /\ batch' = batch \ {w}
         /\ IF batchClock > MaxTs THEN
               /\ reqError' = [reqError EXCEPT ![w] = "Clock"]
               /\ UNCHANGED <<lastTs, counter, slotTs, slotCnt>>
            ELSE
               LET now == batchClock
               IN \/ /\ now > lastTs
                     /\ \E seed \in 0..SeedMax:
                          /\ lastTs'   = now
                          /\ counter'  = seed
                          /\ slotTs'   = [slotTs   EXCEPT ![w] = now]
                          /\ slotCnt'  = [slotCnt  EXCEPT ![w] = seed]
                          /\ reqError' = [reqError EXCEPT ![w] = "None"]
                  \/ /\ now <= lastTs
                     /\ counter < MaxCnt
                     /\ counter'  = counter + 1
                     /\ slotTs'   = [slotTs   EXCEPT ![w] = lastTs]
                     /\ slotCnt'  = [slotCnt  EXCEPT ![w] = counter + 1]
                     /\ reqError' = [reqError EXCEPT ![w] = "None"]
                     /\ UNCHANGED <<lastTs>>
                  \/ /\ now <= lastTs
                     /\ counter = MaxCnt
                     /\ lastTs < MaxTs
                     /\ \E seed \in 0..SeedMax:
                          /\ lastTs'   = lastTs + 1
                          /\ counter'  = seed
                          /\ slotTs'   = [slotTs   EXCEPT ![w] = lastTs + 1]
                          /\ slotCnt'  = [slotCnt  EXCEPT ![w] = seed]
                          /\ reqError' = [reqError EXCEPT ![w] = "None"]
                  \/ /\ now <= lastTs
                     /\ counter = MaxCnt
                     /\ lastTs = MaxTs
                     /\ reqError' = [reqError EXCEPT ![w] = "Exhausted"]
                     /\ UNCHANGED <<lastTs, counter, slotTs, slotCnt>>
         /\ reqState' = [reqState EXCEPT ![w] = "Done"]
         /\ pc'       = [pc       EXCEPT ![t] = IF batch \ {w} = {} THEN "CombineScan" ELSE "CombineServe"]
    /\ UNCHANGED <<lock, batchClock, callNum, completed, exhausted, rejected,
                   hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Contended waiter observes Done (releases slot Done -> Free) OR takes over free lock
WaitSpin(t) ==
    /\ pc[t] = "WaitSpin"
    /\ \/ /\ reqState[t] = "Done"
          /\ reqState' = [reqState EXCEPT ![t] = "Free"]
          /\ pc'       = [pc       EXCEPT ![t] = "Finish"]
          /\ UNCHANGED <<lock>>
       \/ /\ reqState[t] = "Waiting"
          /\ lock = 0
          /\ lock' = t
          /\ pc'   = [pc EXCEPT ![t] = "CombineScan"]
          /\ UNCHANGED <<reqState>>
    /\ UNCHANGED <<batch, batchClock, lastTs, counter, callNum, reqError,
                   slotTs, slotCnt, completed, exhausted, rejected, hbBefore,
                   resTs, resCnt, resMsb, resLsb>>

Finish(t) ==
    /\ pc[t] = "Finish"
    /\ LET cid == <<t, callNum[t]>>
       IN \/ /\ reqError[t] = "Clock"
             /\ rejected' = rejected \cup {cid}
             /\ pc'       = [pc EXCEPT ![t] = "Idle"]
             /\ UNCHANGED <<completed, exhausted, resTs, resCnt, resMsb, resLsb>>
          \/ /\ reqError[t] = "Exhausted"
             /\ exhausted' = exhausted \cup {cid}
             /\ pc'        = [pc EXCEPT ![t] = "Idle"]
             /\ UNCHANGED <<completed, rejected, resTs, resCnt, resMsb, resLsb>>
          \/ /\ reqError[t] = "None"
             /\ \E randLow \in 0..MaxRand:
                  /\ resTs'     = [resTs     EXCEPT ![cid] = slotTs[t]]
                  /\ resCnt'    = [resCnt    EXCEPT ![cid] = slotCnt[t]]
                  /\ resMsb'    = [resMsb    EXCEPT ![cid] = PackMsb(slotTs[t], slotCnt[t])]
                  /\ resLsb'    = [resLsb    EXCEPT ![cid] = PackLsb(slotCnt[t], randLow)]
                  /\ completed' = completed \cup {cid}
                  /\ pc'        = [pc        EXCEPT ![t] = "Idle"]
                  /\ UNCHANGED <<exhausted, rejected>>
    /\ UNCHANGED <<lock, batch, batchClock, lastTs, counter, callNum, reqState,
                   reqError, slotTs, slotCnt, hbBefore>>

Done ==
    /\ \A t \in Threads: pc[t] = "Idle" /\ callNum[t] = MaxCallsPerThread
    /\ UNCHANGED vars

Next ==
    \/ \E t \in Threads:
         Invoke(t) \/ TryLock(t) \/ FastAlloc(t) \/ CombineScan(t)
         \/ ReleaseLock(t) \/ CombineServe(t) \/ WaitSpin(t) \/ Finish(t)
    \/ Done

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ \A t \in Threads:
         WF_vars(TryLock(t) \/ FastAlloc(t) \/ CombineScan(t) \/ ReleaseLock(t)
                 \/ CombineServe(t) \/ WaitSpin(t) \/ Finish(t))

-----------------------------------------------------------------------------

TypeOK ==
    /\ lock \in ({0} \cup Threads)
    /\ batch \subseteq Threads
    /\ batchClock \in 0..(MaxTs + 1)
    /\ lastTs \in (-1)..MaxTs
    /\ counter \in 0..MaxCnt
    /\ pc \in [Threads -> {"Idle", "TryLock", "FastAlloc", "CombineScan",
                           "ReleaseLock", "CombineServe", "WaitSpin", "Finish"}]
    /\ callNum \in [Threads -> 0..MaxCallsPerThread]
    /\ reqState \in [Threads -> {"Free", "Waiting", "Done"}]
    /\ reqError \in [Threads -> {"None", "Clock", "Exhausted"}]
    /\ completed \subseteq CallIds
    /\ exhausted \subseteq CallIds
    /\ rejected \subseteq CallIds
    /\ \A c \in CallIds: resMsb[c] \in 0..(MaxMsbBound - 1)
    /\ \A c \in CallIds: resLsb[c] \in 0..(MaxLsbBound - 1)

OutcomeDisjointness ==
    /\ completed \cap exhausted = {}
    /\ completed \cap rejected = {}
    /\ exhausted \cap rejected = {}

GlobalUniqueness ==
    \A a, b \in completed:
        (a # b) => (resMsb[a] # resMsb[b] \/ resLsb[a] # resLsb[b])

GlobalRealTimeLinearizability ==
    \A a, b \in completed:
        (a \in hbBefore[b]) => UuidLt(resMsb[a], resLsb[a], resMsb[b], resLsb[b])

BitPackingOrderPreserving ==
    \A a, b \in completed:
        SlotLt(resTs[a], resCnt[a], resTs[b], resCnt[b])
            => UuidLt(resMsb[a], resLsb[a], resMsb[b], resLsb[b])

MonotonicState ==
    [][(lastTs' > lastTs) \/ (lastTs' = lastTs /\ counter' >= counter)]_vars

EventualOutcome ==
    \A t \in Threads, k \in 1..MaxCallsPerThread:
        (pc[t] # "Idle" /\ callNum[t] = k)
            ~> (<<t, k>> \in (completed \cup exhausted \cup rejected))

=============================================================================
