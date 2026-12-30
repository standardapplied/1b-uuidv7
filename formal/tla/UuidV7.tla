------------------------------- MODULE UuidV7 -------------------------------
(*
 * Bounded TLA+ model of SAIL's Baseline UUIDv7 Generator
 * (com.standardapplied.uuidv7.entries.baseline.BaselineUuidV7Factory).
 *
 * Models concurrent threads sharing one generator under an adversarial
 * non-deterministic clock (pre-epoch negative, frozen, backward jumps, forward
 * leaps, MaxTs, and out-of-range MaxTs + 1) with multi-step execution:
 *   1. Invoke            (records exact real-time happens-before predecessors)
 *   2. ReadClock         (reads wall clock OUTSIDE the monitor; rejects > MaxTs)
 *   3. RejectOutOfRange  (throws without mutating shared state, permitting recovery)
 *   4. AcquireSlot       (atomic state transition on (lastTs, counter))
 *   5. AssembleReturn    (draws lower CSPRNG bits and packs RFC 9562 (msb, lsb)
 *                         OUTSIDE the monitor)
 *
 * Scope note: TLC exhaustively checks finite bounded configurations (see .cfg
 * files). This provides strong bounded model-checking evidence for the
 * concurrent state machine and bit-packing algebra; it is not a machine-checked
 * proof of Java bytecode or JVM lock fairness.
 *)
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS
    Threads,            \* Set of concurrent thread IDs
    MaxCallsPerThread,  \* Bound on invocations per thread
    MaxTs,              \* Models 2^48 - 1 (scaled finite bound)
    CntHiBits,          \* Models 12 bits in rand_a (scaled)
    CntLoBits,          \* Models 12 bits in top of rand_b (scaled)
    RandBits            \* Models 50 fresh CSPRNG bits in bottom of rand_b (scaled)

CntBits == CntHiBits + CntLoBits
MaxCnt  == (2 ^ CntBits) - 1
SeedMax == (2 ^ (CntBits - 1)) - 1   \* MSB guard bit = 0
MaxRand == (2 ^ RandBits) - 1

VerShift   == CntHiBits
TsShift    == CntHiBits + 4
CntLoShift == RandBits
VarShift   == RandBits + CntLoBits

MaxMsbBound == (MaxTs + 1) * (2 ^ TsShift)
MaxLsbBound == 4 * (2 ^ VarShift)

Version7   == 7
Variant10  == 2

CallIds == Threads \X (1..MaxCallsPerThread)

VARIABLES
    lastTs,         \* Shared state: -1 initially, then 0..MaxTs
    counter,        \* Shared state: 0..MaxCnt
    pc,             \* Per-thread program counter
    callNum,        \* Per-thread invocation count
    obsClock,       \* Per-thread clock sample read outside the monitor
    slotTs,         \* Per-thread allocated timestamp
    slotCnt,        \* Per-thread allocated counter
    completed,      \* Completed CallIds that returned a UUID
    exhausted,      \* CallIds that explicitly raised 48-bit exhaustion
    rejected,       \* CallIds that explicitly rejected rawNow > MaxTs
    hbBefore,       \* [CallIds -> SUBSET CallIds]: completed calls before invoke
    resTs,          \* [CallIds -> 0..MaxTs]: timestamp component of result
    resCnt,         \* [CallIds -> 0..MaxCnt]: counter component of result
    resMsb,         \* [CallIds -> Nat]: packed RFC 9562 MSB
    resLsb          \* [CallIds -> Nat]: packed RFC 9562 LSB

vars == <<lastTs, counter, pc, callNum, obsClock, slotTs, slotCnt,
          completed, exhausted, rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

PackMsb(ts, cnt) ==
    LET cntHi == cnt \div (2 ^ CntLoBits)
    IN  (ts * (2 ^ TsShift)) + (Version7 * (2 ^ VerShift)) + cntHi

PackLsb(cnt, randLow) ==
    LET cntLo == cnt % (2 ^ CntLoBits)
    IN  (Variant10 * (2 ^ VarShift)) + (cntLo * (2 ^ CntLoShift)) + randLow

ExtractTs(msb)    == msb \div (2 ^ TsShift)
ExtractVer(msb)   == (msb \div (2 ^ VerShift)) % 16
ExtractCntHi(msb) == msb % (2 ^ CntHiBits)
ExtractVar(lsb)   == lsb \div (2 ^ VarShift)
ExtractCntLo(lsb) == (lsb \div (2 ^ CntLoShift)) % (2 ^ CntLoBits)
ExtractCnt(msb, lsb) == ExtractCntHi(msb) * (2 ^ CntLoBits) + ExtractCntLo(lsb)

UuidLt(msbA, lsbA, msbB, lsbB) ==
    (msbA < msbB) \/ (msbA = msbB /\ lsbA < lsbB)

SlotLt(tsA, cntA, tsB, cntB) ==
    (tsA < tsB) \/ (tsA = tsB /\ cntA < cntB)

-----------------------------------------------------------------------------

Init ==
    /\ lastTs    = -1
    /\ counter   = 0
    /\ pc        = [t \in Threads |-> "Idle"]
    /\ callNum   = [t \in Threads |-> 0]
    /\ obsClock  = [t \in Threads |-> 0]
    /\ slotTs    = [t \in Threads |-> 0]
    /\ slotCnt   = [t \in Threads |-> 0]
    /\ completed = {}
    /\ exhausted = {}
    /\ rejected  = {}
    /\ hbBefore  = [c \in CallIds |-> {}]
    /\ resTs     = [c \in CallIds |-> 0]
    /\ resCnt    = [c \in CallIds |-> 0]
    /\ resMsb    = [c \in CallIds |-> 0]
    /\ resLsb    = [c \in CallIds |-> 0]

\* Step 1: Thread t invokes next() and snapshots all already-completed calls.
Invoke(t) ==
    /\ pc[t] = "Idle"
    /\ callNum[t] < MaxCallsPerThread
    /\ LET cid == <<t, callNum[t] + 1>>
       IN /\ callNum'  = [callNum  EXCEPT ![t] = @ + 1]
          /\ pc'       = [pc       EXCEPT ![t] = "ReadClock"]
          /\ hbBefore' = [hbBefore EXCEPT ![cid] = completed]
    /\ UNCHANGED <<lastTs, counter, obsClock, slotTs, slotCnt,
                   completed, exhausted, rejected, resTs, resCnt, resMsb, resLsb>>

\* Step 2: Thread t reads an adversarial wall clock outside the monitor.
\* Includes negative (-1), valid (0..MaxTs), and out-of-range (MaxTs + 1).
ReadClock(t) ==
    /\ pc[t] = "ReadClock"
    /\ \E rawNow \in (-1)..(MaxTs + 1):
         IF rawNow > MaxTs THEN
            /\ obsClock' = [obsClock EXCEPT ![t] = MaxTs + 1]
            /\ pc'       = [pc       EXCEPT ![t] = "RejectOutOfRange"]
         ELSE
            LET clampedNow == IF rawNow < 0 THEN 0 ELSE rawNow
            IN /\ obsClock' = [obsClock EXCEPT ![t] = clampedNow]
               /\ pc'       = [pc       EXCEPT ![t] = "AcquireSlot"]
    /\ UNCHANGED <<lastTs, counter, callNum, slotTs, slotCnt,
                   completed, exhausted, rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Step 2b: Out-of-range clock raises IllegalStateException without mutating state.
RejectOutOfRange(t) ==
    /\ pc[t] = "RejectOutOfRange"
    /\ LET cid == <<t, callNum[t]>>
       IN /\ rejected' = rejected \cup {cid}
          /\ pc'       = [pc EXCEPT ![t] = "Idle"]
    /\ UNCHANGED <<lastTs, counter, callNum, obsClock, slotTs, slotCnt,
                   completed, exhausted, hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Step 3: Thread t atomically acquires (ts, cnt) inside the synchronized block.
AcquireSlot(t) ==
    /\ pc[t] = "AcquireSlot"
    /\ LET now == obsClock[t]
           cid == <<t, callNum[t]>>
       IN \/ \* Case 1: Clock advanced past lastTs -> random counter seed with guard bit 0
             /\ now > lastTs
             /\ \E seed \in 0..SeedMax:
                  /\ lastTs'  = now
                  /\ counter' = seed
                  /\ slotTs'  = [slotTs  EXCEPT ![t] = now]
                  /\ slotCnt' = [slotCnt EXCEPT ![t] = seed]
                  /\ pc'      = [pc      EXCEPT ![t] = "AssembleReturn"]
                  /\ UNCHANGED <<exhausted>>
          \/ \* Case 2: Same ms or backward clock jump, counter has room -> increment
             /\ now <= lastTs
             /\ counter < MaxCnt
             /\ counter' = counter + 1
             /\ slotTs'  = [slotTs  EXCEPT ![t] = lastTs]
             /\ slotCnt' = [slotCnt EXCEPT ![t] = counter + 1]
             /\ pc'      = [pc      EXCEPT ![t] = "AssembleReturn"]
             /\ UNCHANGED <<lastTs, exhausted>>
          \/ \* Case 3a: Counter exhausted, timestamp has room -> logical rollover + random seed
             /\ now <= lastTs
             /\ counter = MaxCnt
             /\ lastTs < MaxTs
             /\ \E seed \in 0..SeedMax:
                  /\ lastTs'  = lastTs + 1
                  /\ counter' = seed
                  /\ slotTs'  = [slotTs  EXCEPT ![t] = lastTs + 1]
                  /\ slotCnt' = [slotCnt EXCEPT ![t] = seed]
                  /\ pc'      = [pc      EXCEPT ![t] = "AssembleReturn"]
                  /\ UNCHANGED <<exhausted>>
          \/ \* Case 3b: Exhausted at (MaxTs, MaxCnt) -> explicit exception, state unchanged
             /\ now <= lastTs
             /\ counter = MaxCnt
             /\ lastTs = MaxTs
             /\ exhausted' = exhausted \cup {cid}
             /\ pc'        = [pc EXCEPT ![t] = "Idle"]
             /\ UNCHANGED <<lastTs, counter, slotTs, slotCnt>>
    /\ UNCHANGED <<callNum, obsClock, completed, rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

\* Step 4: Thread t draws trailing CSPRNG bits and packs (msb, lsb) OUTSIDE the monitor.
AssembleReturn(t) ==
    /\ pc[t] = "AssembleReturn"
    /\ LET cid == <<t, callNum[t]>>
           ts  == slotTs[t]
           cnt == slotCnt[t]
       IN \E randLow \in 0..MaxRand:
            /\ resTs'     = [resTs     EXCEPT ![cid] = ts]
            /\ resCnt'    = [resCnt    EXCEPT ![cid] = cnt]
            /\ resMsb'    = [resMsb    EXCEPT ![cid] = PackMsb(ts, cnt)]
            /\ resLsb'    = [resLsb    EXCEPT ![cid] = PackLsb(cnt, randLow)]
            /\ completed' = completed \cup {cid}
            /\ pc'        = [pc        EXCEPT ![t] = "Idle"]
    /\ UNCHANGED <<lastTs, counter, callNum, obsClock, slotTs, slotCnt, exhausted, rejected, hbBefore>>

\* Terminal stutter step once all bounded invocations have finished
Done ==
    /\ \A t \in Threads: pc[t] = "Idle" /\ callNum[t] = MaxCallsPerThread
    /\ UNCHANGED vars

Next ==
    \/ \E t \in Threads:
         Invoke(t) \/ ReadClock(t) \/ RejectOutOfRange(t) \/ AcquireSlot(t) \/ AssembleReturn(t)
    \/ Done

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ \A t \in Threads:
         WF_vars(ReadClock(t) \/ RejectOutOfRange(t) \/ AcquireSlot(t) \/ AssembleReturn(t))

-----------------------------------------------------------------------------
\* SAFETY INVARIANTS

TypeOK ==
    /\ lastTs \in (-1)..MaxTs
    /\ counter \in 0..MaxCnt
    /\ pc \in [Threads -> {"Idle", "ReadClock", "RejectOutOfRange", "AcquireSlot", "AssembleReturn"}]
    /\ callNum \in [Threads -> 0..MaxCallsPerThread]
    /\ obsClock \in [Threads -> 0..(MaxTs + 1)]
    /\ slotTs \in [Threads -> 0..MaxTs]
    /\ slotCnt \in [Threads -> 0..MaxCnt]
    /\ completed \subseteq CallIds
    /\ exhausted \subseteq CallIds
    /\ rejected \subseteq CallIds
    /\ \A c \in CallIds: hbBefore[c] \subseteq CallIds
    /\ resTs \in [CallIds -> 0..MaxTs]
    /\ resCnt \in [CallIds -> 0..MaxCnt]
    /\ \A c \in CallIds: resMsb[c] \in 0..(MaxMsbBound - 1)
    /\ \A c \in CallIds: resLsb[c] \in 0..(MaxLsbBound - 1)

OutcomeDisjointness ==
    /\ completed \cap exhausted = {}
    /\ completed \cap rejected = {}
    /\ exhausted \cap rejected = {}
    /\ (exhausted # {}) => (lastTs = MaxTs /\ counter = MaxCnt)

Rfc9562Structure ==
    \A c \in completed:
        /\ ExtractTs(resMsb[c])  = resTs[c]
        /\ ExtractTs(resMsb[c]) \in 0..MaxTs
        /\ ExtractVer(resMsb[c]) = Version7
        /\ ExtractVar(resLsb[c]) = Variant10
        /\ ExtractCnt(resMsb[c], resLsb[c]) = resCnt[c]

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

NoSilentWraparound ==
    \A c \in completed: resTs[c] <= lastTs

-----------------------------------------------------------------------------
\* ACTION & LIVENESS PROPERTIES

\* Shared (lastTs, counter) state NEVER regresses on any step
MonotonicState ==
    [][(lastTs' > lastTs) \/ (lastTs' = lastTs /\ counter' >= counter)]_vars

\* Every invoked call eventually reaches a concrete terminal outcome
EventualOutcome ==
    \A t \in Threads, k \in 1..MaxCallsPerThread:
        (pc[t] # "Idle" /\ callNum[t] = k)
            ~> (<<t, k>> \in (completed \cup exhausted \cup rejected))

=============================================================================
