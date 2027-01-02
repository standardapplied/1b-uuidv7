---------------------------- MODULE MadpillarXadd ----------------------------
(*
 * Bounded TLA+ model of madpillar's single-atomic-operation (VarHandle.getAndAdd)
 * Epoch-based UUIDv7 protocol with serialized millisecond/epoch transitions
 * (com.standardapplied.uuidv7.entries.madpillar_aes_xadd.MadpillarAesXaddFactory).
 *
 * Fine-grained interleavings explicitly modeled:
 *   1. Separated ReadClock -> CheckCachedTs -> LoadEpoch -> FastXadd steps so a
 *      fast-path caller can observe an older `currentEpoch` after `cachedTs`
 *      and execute `getAndAdd(1)` on a stale epoch racing against SlowPath.
 *   2. Fine-grained SlowPath under `slowLock`:
 *      - `SlowAcquire`  : acquires `slowLock`, inspects `isExhausted` / `currentEpoch`
 *      - `SlowInPlace`  : reads `ep` state and either falls back to fast XADD on `ep`,
 *                         attempts in-place CAS (explicitly checking whether a
 *                         concurrent `FastXadd` changed `epCnt[ep]` since read, or
 *                         retrying/falling back to rotation), or prepares rotation
 *      - `SlowSeal`     : atomically sets `SEALED_BIT` on the retiring epoch BEFORE
 *                         publishing the replacement epoch (fast-path XADDs can
 *                         interleave between Seal, PublishEpoch, PublishCachedTs,
 *                         and ReleaseLock!)
 *      - `SlowPublishEp`: publishes `currentEpoch := pendingEp`
 *      - `SlowPublishTs`: publishes `cachedTs := pendingTs` and releases `slowLock`
 *   3. Post-overflow / post-seal XADD counting (`epInvalidAdds[e]`): every rejected
 *      `FastXadd` on an already-overflowed or sealed epoch increments `epInvalidAdds[e]`.
 *      `InvalidAddsBounded` checks `epInvalidAdds[e] < 2^CntBits`, matching the Java
 *      refinement invariant that fewer than `2^42` concurrent threads cannot wrap
 *      the overflow or sealed bits back to 0.
 *   4. Per-invocation clock reflection (`ClockReflection`): every completed call
 *      satisfies `resTs[c] >= invClock[c]`.
 *
 * Scope note: Models sequential consistency with bounded threads/calls and scaled
 * bit widths; does not model JVM weak-memory reordering (addressed in Java via
 * `getAcquire`/`setRelease` + `getAndAdd`), CSPRNG provider failures, or ASCII
 * formatting (verified by golden-vector and boundary tests).
 *)
EXTENDS Naturals, Integers, FiniteSets

CONSTANTS
    Threads,
    MaxCallsPerThread,
    MaxTs,
    CntHiBits,
    CntLoBits,
    RandBits,
    InitNearOverflow    \* BOOLEAN: FALSE for clean start, TRUE to start near MaxCnt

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

\* Epoch 0 = null/uninitialized; at most 1 + total calls epochs created
MaxEpochs == Cardinality(Threads) * MaxCallsPerThread + 1
EpochIds  == 0..MaxEpochs

CallIds == Threads \X (1..MaxCallsPerThread)

VARIABLES
    slowLock,       \* 0 = free, or owning thread id \in Threads
    cachedTs,       \* Read-mostly cached high-water timestamp: -1..MaxTs
    currentEpoch,   \* Current Epoch ID in EpochIds (0 = null)
    nextEpId,       \* Next unused Epoch ID in 1..(MaxEpochs + 1)
    epTs,           \* [EpochIds -> 0..MaxTs]: logical timestamp of each Epoch
    epCnt,          \* [EpochIds -> 0..MaxCnt]: counter of each Epoch
    epSealed,       \* [EpochIds -> BOOLEAN]: SEALED_BIT of each Epoch
    epOverflow,     \* [EpochIds -> BOOLEAN]: OVERFLOW_BIT of each Epoch
    epInvalidAdds,  \* [EpochIds -> Nat]: count of failed XADDs after overflow/seal
    isExhausted,    \* Terminal exhaustion flag at (MaxTs, MaxCnt)
    pc,             \* Per-thread program counter
    callNum,        \* Per-thread invocation counter
    obsClock,       \* Per-thread observed clock (0..MaxTs+1)
    myEp,           \* Per-thread snapshotted Epoch reference (may go stale!)
    readCnt,        \* Per-thread observed counter for CAS comparison in SlowPath
    pendingEp,      \* Epoch ID being installed during SlowSeal -> SlowPublishEp -> SlowPublishTs
    pendingTs,      \* Timestamp being published during SlowPublishTs
    slotTs,         \* Per-thread allocated timestamp
    slotCnt,        \* Per-thread allocated counter
    completed,      \* Completed CallIds
    exhaustedCalls, \* Exhausted CallIds
    rejected,       \* Out-of-range clock CallIds
    hbBefore,       \* Real-time happens-before predecessors at Invoke
    invClock,       \* [CallIds -> 0..MaxTs]: valid clamped clock sampled by each call
    resTs,
    resCnt,
    resMsb,
    resLsb

vars == <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed, epOverflow,
          epInvalidAdds, isExhausted, pc, callNum, obsClock, myEp, readCnt, pendingEp,
          pendingTs, slotTs, slotCnt, completed, exhaustedCalls, rejected, hbBefore,
          invClock, resTs, resCnt, resMsb, resLsb>>

PackMsb(ts, cnt) ==
    (ts * (2 ^ TsShift)) + (Version7 * (2 ^ VerShift)) + (cnt \div (2 ^ CntLoBits))

PackLsb(cnt, randLow) ==
    (Variant10 * (2 ^ VarShift)) + ((cnt % (2 ^ CntLoBits)) * (2 ^ CntLoShift)) + randLow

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

ActiveTs  == IF currentEpoch = 0 THEN -1 ELSE epTs[currentEpoch]
ActiveCnt == IF currentEpoch = 0 THEN 0  ELSE epCnt[currentEpoch]

-----------------------------------------------------------------------------

Init ==
    /\ slowLock       = 0
    /\ cachedTs       = IF InitNearOverflow THEN 0 ELSE -1
    /\ currentEpoch   = IF InitNearOverflow THEN 1 ELSE 0
    /\ nextEpId       = IF InitNearOverflow THEN 2 ELSE 1
    /\ epTs           = [e \in EpochIds |-> 0]
    /\ epCnt          = [e \in EpochIds |-> IF InitNearOverflow /\ e = 1 THEN MaxCnt - 1 ELSE 0]
    /\ epSealed       = [e \in EpochIds |-> (e = 0)]
    /\ epOverflow     = [e \in EpochIds |-> FALSE]
    /\ epInvalidAdds  = [e \in EpochIds |-> 0]
    /\ isExhausted    = FALSE
    /\ pc             = [t \in Threads |-> "Idle"]
    /\ callNum        = [t \in Threads |-> 0]
    /\ obsClock       = [t \in Threads |-> 0]
    /\ myEp           = [t \in Threads |-> 0]
    /\ readCnt        = [t \in Threads |-> 0]
    /\ pendingEp      = 0
    /\ pendingTs      = 0
    /\ slotTs         = [t \in Threads |-> 0]
    /\ slotCnt        = [t \in Threads |-> 0]
    /\ completed      = {}
    /\ exhaustedCalls = {}
    /\ rejected       = {}
    /\ hbBefore       = [c \in CallIds |-> {}]
    /\ invClock       = [c \in CallIds |-> 0]
    /\ resTs          = [c \in CallIds |-> 0]
    /\ resCnt         = [c \in CallIds |-> 0]
    /\ resMsb         = [c \in CallIds |-> 0]
    /\ resLsb         = [c \in CallIds |-> 0]

Invoke(t) ==
    /\ pc[t] = "Idle"
    /\ callNum[t] < MaxCallsPerThread
    /\ LET cid == <<t, callNum[t] + 1>>
       IN /\ callNum'  = [callNum  EXCEPT ![t] = @ + 1]
          /\ pc'       = [pc       EXCEPT ![t] = "ReadClock"]
          /\ hbBefore' = [hbBefore EXCEPT ![cid] = completed]
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, obsClock, myEp, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, invClock, resTs, resCnt, resMsb, resLsb>>

ReadClock(t) ==
    /\ pc[t] = "ReadClock"
    /\ LET cid == <<t, callNum[t]>>
       IN \E rawNow \in (-1)..(MaxTs + 1):
            IF rawNow > MaxTs THEN
               /\ obsClock' = [obsClock EXCEPT ![t] = MaxTs + 1]
               /\ pc'       = [pc       EXCEPT ![t] = "RejectOutOfRange"]
               /\ UNCHANGED <<invClock>>
            ELSE
               LET now == IF rawNow < 0 THEN 0 ELSE rawNow
               IN /\ obsClock' = [obsClock EXCEPT ![t] = now]
                  /\ invClock' = [invClock EXCEPT ![cid] = now]
                  /\ pc'       = [pc       EXCEPT ![t] = "CheckCachedTs"]
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, callNum, myEp, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, hbBefore, resTs, resCnt, resMsb, resLsb>>

RejectOutOfRange(t) ==
    /\ pc[t] = "RejectOutOfRange"
    /\ LET cid == <<t, callNum[t]>>
       IN /\ rejected' = rejected \cup {cid}
          /\ pc'       = [pc EXCEPT ![t] = "Idle"]
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, callNum, obsClock, myEp,
                   readCnt, pendingEp, pendingTs, slotTs, slotCnt, completed,
                   exhaustedCalls, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 2a: Read CACHED_TS.getAcquire(this) (separated from LoadEpoch!)
CheckCachedTs(t) ==
    /\ pc[t] = "CheckCachedTs"
    /\ IF obsClock[t] <= cachedTs THEN
          pc' = [pc EXCEPT ![t] = "LoadEpoch"]
       ELSE
          pc' = [pc EXCEPT ![t] = "SlowAcquire"]
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, callNum, obsClock, myEp,
                   readCnt, pendingEp, pendingTs, slotTs, slotCnt, completed,
                   exhaustedCalls, rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 2b: Read CURRENT_EPOCH.getAcquire(this) (may go stale before FastXadd!)
LoadEpoch(t) ==
    /\ pc[t] = "LoadEpoch"
    /\ IF currentEpoch # 0 THEN
          /\ myEp' = [myEp EXCEPT ![t] = currentEpoch]
          /\ pc'   = [pc   EXCEPT ![t] = "FastXadd"]
       ELSE
          /\ pc'   = [pc   EXCEPT ![t] = "SlowAcquire"]
          /\ UNCHANGED <<myEp>>
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, callNum, obsClock, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 3: Single atomic getAndAdd(1) on snapshotted Epoch `myEp[t]`
FastXadd(t) ==
    /\ pc[t] = "FastXadd"
    /\ LET ep == myEp[t]
       IN IF ~epSealed[ep] /\ ~epOverflow[ep] /\ epCnt[ep] < MaxCnt THEN
             /\ epCnt'   = [epCnt   EXCEPT ![ep] = @ + 1]
             /\ slotTs'  = [slotTs  EXCEPT ![t]  = epTs[ep]]
             /\ slotCnt' = [slotCnt EXCEPT ![t]  = epCnt[ep] + 1]
             /\ pc'      = [pc      EXCEPT ![t]  = "AssembleReturn"]
             /\ UNCHANGED <<epOverflow, epInvalidAdds>>
          ELSE IF ~epSealed[ep] /\ ~epOverflow[ep] /\ epCnt[ep] = MaxCnt THEN
             \* First carry past MaxCnt sets OVERFLOW_BIT; slot rejected -> SlowAcquire
             /\ epOverflow' = [epOverflow EXCEPT ![ep] = TRUE]
             /\ pc'         = [pc         EXCEPT ![t]  = "SlowAcquire"]
             /\ UNCHANGED <<epCnt, epInvalidAdds, slotTs, slotCnt>>
          ELSE
             \* Already overflowed or sealed: XADD increments invalid counter -> SlowAcquire
             /\ epInvalidAdds' = [epInvalidAdds EXCEPT ![ep] = @ + 1]
             /\ pc'            = [pc            EXCEPT ![t]  = "SlowAcquire"]
             /\ UNCHANGED <<epCnt, epOverflow, slotTs, slotCnt>>
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epSealed,
                   isExhausted, callNum, obsClock, myEp, readCnt, pendingEp, pendingTs,
                   completed, exhaustedCalls, rejected, hbBefore, invClock,
                   resTs, resCnt, resMsb, resLsb>>

\* Step 4a: Acquire `synchronized (slowLock)` and snapshot `currentEpoch` / `cur`
SlowAcquire(t) ==
    /\ pc[t] = "SlowAcquire"
    /\ slowLock = 0
    /\ LET cid == <<t, callNum[t]>>
           ep  == currentEpoch
       IN IF isExhausted THEN
             /\ exhaustedCalls' = exhaustedCalls \cup {cid}
             /\ pc'             = [pc EXCEPT ![t] = "Idle"]
             /\ UNCHANGED <<slowLock, myEp, readCnt>>
          ELSE
             /\ slowLock' = t
             /\ myEp'     = [myEp    EXCEPT ![t] = ep]
             /\ readCnt'  = [readCnt EXCEPT ![t] = IF ep = 0 THEN 0 ELSE epCnt[ep]]
             /\ pc'       = [pc      EXCEPT ![t] = "SlowDecide"]
             /\ UNCHANGED <<exhaustedCalls>>
    /\ UNCHANGED <<cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed, epOverflow,
                   epInvalidAdds, isExhausted, callNum, obsClock, pendingEp, pendingTs,
                   slotTs, slotCnt, completed, rejected, hbBefore, invClock,
                   resTs, resCnt, resMsb, resLsb>>

\* Step 4b: Under slowLock — handle first init, same-ms XADD, in-place CAS (with real
\* concurrent-XADD failure check!), seal-and-rotate preparation, or terminal exhaustion.
SlowDecide(t) ==
    /\ pc[t] = "SlowDecide"
    /\ slowLock = t
    /\ LET now == obsClock[t]
           cid == <<t, callNum[t]>>
           ep  == myEp[t]
       IN \/ \* First initialization (currentEpoch = 0): create Epoch 1, then publish
             /\ ep = 0
             /\ \E seed \in 0..SeedMax:
                  LET newEp == nextEpId
                  IN /\ epTs'       = [epTs       EXCEPT ![newEp] = now]
                     /\ epCnt'      = [epCnt      EXCEPT ![newEp] = seed]
                     /\ epSealed'   = [epSealed   EXCEPT ![newEp] = FALSE]
                     /\ epOverflow' = [epOverflow EXCEPT ![newEp] = FALSE]
                     /\ nextEpId'   = nextEpId + 1
                     /\ pendingEp'  = newEp
                     /\ pendingTs'  = now
                     /\ slotTs'     = [slotTs     EXCEPT ![t] = now]
                     /\ slotCnt'    = [slotCnt    EXCEPT ![t] = seed]
                     /\ pc'         = [pc         EXCEPT ![t] = "SlowPublishEp"]
                     /\ UNCHANGED <<slowLock, cachedTs, isExhausted, exhaustedCalls, readCnt>>
          \/ \* Active unoverflowed epoch, now <= epTs[ep]: fast XADD under lock
             /\ ep # 0
             /\ ~epOverflow[ep]
             /\ now <= epTs[ep]
             /\ IF epCnt[ep] < MaxCnt THEN
                   /\ epCnt'    = [epCnt   EXCEPT ![ep] = @ + 1]
                   /\ slotTs'   = [slotTs  EXCEPT ![t]  = epTs[ep]]
                   /\ slotCnt'  = [slotCnt EXCEPT ![t]  = epCnt[ep] + 1]
                   /\ slowLock' = 0
                   /\ pc'       = [pc      EXCEPT ![t]  = "AssembleReturn"]
                   /\ UNCHANGED <<cachedTs, nextEpId, epTs, epSealed, epOverflow,
                                  isExhausted, pendingEp, pendingTs, exhaustedCalls, readCnt>>
                ELSE
                   \* Overflow occurred on XADD under lock -> fall through to overflow path
                   /\ epOverflow' = [epOverflow EXCEPT ![ep] = TRUE]
                   /\ pc'         = [pc         EXCEPT ![t]  = "SlowDecide"]
                   /\ UNCHANGED <<slowLock, cachedTs, nextEpId, epTs, epCnt, epSealed,
                                  isExhausted, pendingEp, pendingTs, slotTs, slotCnt,
                                  exhaustedCalls, readCnt>>
          \/ \* Active unoverflowed epoch, now > epTs[ep]: attempt in-place CAS
             \* Succeeds ONLY if concurrent FastXadd did NOT change epCnt[ep] since readCnt[t]!
             /\ ep # 0
             /\ ~epOverflow[ep]
             /\ now > epTs[ep]
             /\ epCnt[ep] = readCnt[t]
             /\ \E seed \in 0..SeedMax:
                  /\ epTs'      = [epTs    EXCEPT ![ep] = now]
                  /\ epCnt'     = [epCnt   EXCEPT ![ep] = seed]
                  /\ pendingTs' = now
                  /\ slotTs'    = [slotTs  EXCEPT ![t]  = now]
                  /\ slotCnt'   = [slotCnt EXCEPT ![t]  = seed]
                  /\ pc'        = [pc      EXCEPT ![t]  = "SlowPublishTs"]
                  /\ UNCHANGED <<slowLock, cachedTs, nextEpId, epSealed, epOverflow,
                                 isExhausted, pendingEp, exhaustedCalls, readCnt>>
          \/ \* Active unoverflowed epoch, now > epTs[ep]: CAS failed (concurrent XADD changed
             \* epCnt[ep]) -> reload readCnt[t] and retry!
             /\ ep # 0
             /\ ~epOverflow[ep]
             /\ now > epTs[ep]
             /\ epCnt[ep] # readCnt[t]
             /\ readCnt' = [readCnt EXCEPT ![t] = epCnt[ep]]
             /\ pc'      = [pc      EXCEPT ![t] = "SlowDecide"]
             /\ UNCHANGED <<slowLock, cachedTs, nextEpId, epTs, epCnt, epSealed, epOverflow,
                            isExhausted, pendingEp, pendingTs, slotTs, slotCnt, exhaustedCalls>>
          \/ \* Active unoverflowed epoch, now > epTs[ep]: rotate to new Epoch (models > MAX_DELTA
             \* or CAS retry limit fallback) -> Seal old epoch in separate step!
             /\ ep # 0
             /\ ~epOverflow[ep]
             /\ now > epTs[ep]
             /\ \E seed \in 0..SeedMax:
                  LET newEp == nextEpId
                  IN /\ epTs'       = [epTs       EXCEPT ![newEp] = now]
                     /\ epCnt'      = [epCnt      EXCEPT ![newEp] = seed]
                     /\ epSealed'   = [epSealed   EXCEPT ![newEp] = FALSE]
                     /\ epOverflow' = [epOverflow EXCEPT ![newEp] = FALSE]
                     /\ nextEpId'   = nextEpId + 1
                     /\ pendingEp'  = newEp
                     /\ pendingTs'  = now
                     /\ slotTs'     = [slotTs     EXCEPT ![t] = now]
                     /\ slotCnt'    = [slotCnt    EXCEPT ![t] = seed]
                     /\ pc'         = [pc         EXCEPT ![t] = "SlowSeal"]
                     /\ UNCHANGED <<slowLock, cachedTs, isExhausted, exhaustedCalls, readCnt>>
          \/ \* Overflowed epoch (epOverflow[ep] = TRUE)
             /\ ep # 0
             /\ epOverflow[ep]
             /\ IF now > epTs[ep] THEN
                   \E seed \in 0..SeedMax:
                     LET newEp == nextEpId
                     IN /\ epTs'       = [epTs       EXCEPT ![newEp] = now]
                        /\ epCnt'      = [epCnt      EXCEPT ![newEp] = seed]
                        /\ epSealed'   = [epSealed   EXCEPT ![newEp] = FALSE]
                        /\ epOverflow' = [epOverflow EXCEPT ![newEp] = FALSE]
                        /\ nextEpId'   = nextEpId + 1
                        /\ pendingEp'  = newEp
                        /\ pendingTs'  = now
                        /\ slotTs'     = [slotTs     EXCEPT ![t] = now]
                        /\ slotCnt'    = [slotCnt    EXCEPT ![t] = seed]
                        /\ pc'         = [pc         EXCEPT ![t] = "SlowSeal"]
                        /\ UNCHANGED <<slowLock, cachedTs, isExhausted, exhaustedCalls, readCnt>>
                ELSE IF epTs[ep] = MaxTs THEN
                   \* Exhausted at (MaxTs, MaxCnt): seal epoch, set exhausted, reset cachedTs = -1
                   /\ epSealed'       = [epSealed EXCEPT ![ep] = TRUE]
                   /\ isExhausted'    = TRUE
                   /\ cachedTs'       = -1
                   /\ slowLock'       = 0
                   /\ exhaustedCalls' = exhaustedCalls \cup {cid}
                   /\ pc'             = [pc EXCEPT ![t] = "Idle"]
                   /\ UNCHANGED <<nextEpId, epTs, epCnt, epOverflow, pendingEp, pendingTs,
                                  slotTs, slotCnt, readCnt>>
                ELSE
                   \E seed \in 0..SeedMax:
                     LET newEp  == nextEpId
                         nextTs == epTs[ep] + 1
                     IN /\ epTs'       = [epTs       EXCEPT ![newEp] = nextTs]
                        /\ epCnt'      = [epCnt      EXCEPT ![newEp] = seed]
                        /\ epSealed'   = [epSealed   EXCEPT ![newEp] = FALSE]
                        /\ epOverflow' = [epOverflow EXCEPT ![newEp] = FALSE]
                        /\ nextEpId'   = nextEpId + 1
                        /\ pendingEp'  = newEp
                        /\ pendingTs'  = nextTs
                        /\ slotTs'     = [slotTs     EXCEPT ![t] = nextTs]
                        /\ slotCnt'    = [slotCnt    EXCEPT ![t] = seed]
                        /\ pc'         = [pc         EXCEPT ![t] = "SlowSeal"]
                        /\ UNCHANGED <<slowLock, cachedTs, isExhausted, exhaustedCalls, readCnt>>
    /\ UNCHANGED <<currentEpoch, epInvalidAdds, callNum, obsClock, myEp, completed,
                   rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 4c: Seal old epoch BEFORE publishing replacement epoch (separate interleaving window!)
SlowSeal(t) ==
    /\ pc[t] = "SlowSeal"
    /\ slowLock = t
    /\ epSealed' = [epSealed EXCEPT ![myEp[t]] = TRUE]
    /\ pc'       = [pc       EXCEPT ![t]       = "SlowPublishEp"]
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epOverflow,
                   epInvalidAdds, isExhausted, callNum, obsClock, myEp, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 4d: Publish `currentEpoch := pendingEp` (separate window before cachedTs update!)
SlowPublishEp(t) ==
    /\ pc[t] = "SlowPublishEp"
    /\ slowLock = t
    /\ currentEpoch' = pendingEp
    /\ pc'           = [pc EXCEPT ![t] = "SlowPublishTs"]
    /\ UNCHANGED <<slowLock, cachedTs, nextEpId, epTs, epCnt, epSealed, epOverflow,
                   epInvalidAdds, isExhausted, callNum, obsClock, myEp, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

\* Step 4e: Publish `cachedTs := pendingTs` and release `slowLock`
SlowPublishTs(t) ==
    /\ pc[t] = "SlowPublishTs"
    /\ slowLock = t
    /\ cachedTs' = pendingTs
    /\ slowLock' = 0
    /\ pc'       = [pc EXCEPT ![t] = "AssembleReturn"]
    /\ UNCHANGED <<currentEpoch, nextEpId, epTs, epCnt, epSealed, epOverflow,
                   epInvalidAdds, isExhausted, callNum, obsClock, myEp, readCnt,
                   pendingEp, pendingTs, slotTs, slotCnt, completed, exhaustedCalls,
                   rejected, hbBefore, invClock, resTs, resCnt, resMsb, resLsb>>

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
    /\ UNCHANGED <<slowLock, cachedTs, currentEpoch, nextEpId, epTs, epCnt, epSealed,
                   epOverflow, epInvalidAdds, isExhausted, callNum, obsClock, myEp,
                   readCnt, pendingEp, pendingTs, slotTs, slotCnt, exhaustedCalls,
                   rejected, hbBefore, invClock>>

Done ==
    /\ \A t \in Threads: pc[t] = "Idle" /\ callNum[t] = MaxCallsPerThread
    /\ UNCHANGED vars

Next ==
    \/ \E t \in Threads:
         Invoke(t) \/ ReadClock(t) \/ RejectOutOfRange(t) \/ CheckCachedTs(t)
         \/ LoadEpoch(t) \/ FastXadd(t) \/ SlowAcquire(t) \/ SlowDecide(t)
         \/ SlowSeal(t) \/ SlowPublishEp(t) \/ SlowPublishTs(t) \/ AssembleReturn(t)
    \/ Done

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ \A t \in Threads:
         WF_vars(ReadClock(t) \/ RejectOutOfRange(t) \/ CheckCachedTs(t)
                 \/ LoadEpoch(t) \/ FastXadd(t) \/ SlowAcquire(t) \/ SlowDecide(t)
                 \/ SlowSeal(t) \/ SlowPublishEp(t) \/ SlowPublishTs(t) \/ AssembleReturn(t))

-----------------------------------------------------------------------------

TypeOK ==
    /\ slowLock \in ({0} \cup Threads)
    /\ cachedTs \in (-1)..MaxTs
    /\ currentEpoch \in EpochIds
    /\ nextEpId \in 1..(MaxEpochs + 1)
    /\ epTs \in [EpochIds -> 0..MaxTs]
    /\ epCnt \in [EpochIds -> 0..MaxCnt]
    /\ epSealed \in [EpochIds -> BOOLEAN]
    /\ epOverflow \in [EpochIds -> BOOLEAN]
    /\ epInvalidAdds \in [EpochIds -> Nat]
    /\ isExhausted \in BOOLEAN
    /\ pc \in [Threads -> {"Idle", "ReadClock", "RejectOutOfRange", "CheckCachedTs",
                           "LoadEpoch", "FastXadd", "SlowAcquire", "SlowDecide",
                           "SlowSeal", "SlowPublishEp", "SlowPublishTs", "AssembleReturn"}]
    /\ callNum \in [Threads -> 0..MaxCallsPerThread]
    /\ obsClock \in [Threads -> 0..(MaxTs + 1)]
    /\ myEp \in [Threads -> EpochIds]
    /\ readCnt \in [Threads -> 0..MaxCnt]
    /\ pendingEp \in EpochIds
    /\ pendingTs \in 0..MaxTs
    /\ slotTs \in [Threads -> 0..MaxTs]
    /\ slotCnt \in [Threads -> 0..MaxCnt]
    /\ completed \subseteq CallIds
    /\ exhaustedCalls \subseteq CallIds
    /\ rejected \subseteq CallIds
    /\ \A c \in CallIds: resMsb[c] \in 0..(MaxMsbBound - 1)
    /\ \A c \in CallIds: resLsb[c] \in 0..(MaxLsbBound - 1)

OutcomeDisjointness ==
    /\ completed \cap exhaustedCalls = {}
    /\ completed \cap rejected = {}
    /\ exhaustedCalls \cap rejected = {}
    /\ (exhaustedCalls # {}) => (isExhausted /\ ActiveTs = MaxTs /\ epOverflow[currentEpoch])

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

\* Direct per-invocation clock reflection: forward jumps are never ignored
ClockReflection ==
    \A c \in completed: resTs[c] >= invClock[c]

\* Refinement check: failed XADDs on any retired/overflowed epoch never reach counter wrap
InvalidAddsBounded ==
    \A e \in EpochIds: epInvalidAdds[e] < (2 ^ CntBits)

CachedTsBounded ==
    cachedTs <= ActiveTs

MonotonicState ==
    [][(ActiveTs' > ActiveTs) \/ (ActiveTs' = ActiveTs /\ ActiveCnt' >= ActiveCnt)]_vars

EventualOutcome ==
    \A t \in Threads, k \in 1..MaxCallsPerThread:
        (pc[t] # "Idle" /\ callNum[t] = k)
            ~> (<<t, k>> \in (completed \cup exhaustedCalls \cup rejected))

=============================================================================
