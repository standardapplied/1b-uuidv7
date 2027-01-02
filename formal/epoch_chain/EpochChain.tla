----------------------------- MODULE EpochChain -----------------------------
(*
 * Bounded TLA+ model of the epoch-chain UUIDv7 protocol
 * (com.standardapplied.uuidv7.entries.epoch_chain.EpochChainFactory).
 *
 * The generator holds one pointer to the newest epoch of an append-only chain.
 * An epoch is immutable except for its counter and is one of two kinds:
 *
 *   owned   only its owner thread issues from it, using a plain load and a plain
 *           store (modelled as two separate steps, OwnerLoad and OwnerStore)
 *   shared  any thread issues from it, using one atomic fetch-and-add
 *
 * Epochs are ordered by (timestamp, kind), owned before shared, and the two kinds
 * use disjoint counter ranges. A thread may finish issuing from an epoch that has
 * already been superseded; the model shows this is still linearizable.
 *
 * Scope note: sequential consistency, bounded threads and calls, scaled bit
 * widths. It does not model JVM weak-memory reordering or exceptions thrown by
 * the clock or the cipher.
 *)
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS
    Threads,
    MaxCallsPerThread,
    MaxTs,
    PhaseSize,      \* Counters per epoch kind (Java: 2^25)
    SeedMax,        \* Largest random starting offset within a kind
    CntLoSize,      \* Counter values carried in rand_b (Java: 2^14)
    RandSize        \* Random suffix values (Java: 2^48)

CntSize  == 2 * PhaseSize
CntHiSize == CntSize \div CntLoSize
CallIds  == Threads \X (1..MaxCallsPerThread)
Shared   == 0       \* `owner` value of a shared epoch; thread ids are >= 1

ASSUME /\ SeedMax < PhaseSize
       /\ CntHiSize * CntLoSize = CntSize
       /\ Shared \notin Threads

VARIABLES
    chain,      \* Sequence of epochs [ts, owner, next, limit]
    pc,
    callNum,
    held,       \* Per-thread index of the epoch being used
    seen,       \* Per-thread index read before a compareAndSet
    now,        \* Per-thread clock reading
    cnt,        \* Per-thread counter value taken from an epoch
    completed, exhausted, rejected,
    hbBefore,   \* Calls already completed when this call was invoked
    fresh,      \* FALSE once any result was older than the clock its call read
    faultsOk,   \* FALSE once any call failed without a legitimate reason
    slot,       \* The (timestamp, counter) each result was packed from
    resMsb, resLsb

vars == <<chain, pc, callNum, held, seen, now, cnt, completed, exhausted,
          rejected, hbBefore, fresh, faultsOk, slot, resMsb, resLsb>>

results  == <<fresh, slot, resMsb, resLsb>>
outcomes == <<completed, exhausted, rejected>>

Clamp(x) == IF x < 0 THEN 0 ELSE x
Current  == Len(chain)

PackMsb(ts, c)   == (ts * 16 + 7) * CntHiSize + (c \div CntLoSize)
PackLsb(c, rand) == (2 * CntLoSize + (c % CntLoSize)) * RandSize + rand

UuidLt(msbA, lsbA, msbB, lsbB) ==
    (msbA < msbB) \/ (msbA = msbB /\ lsbA < lsbB)

SlotLt(tsA, cA, tsB, cB) == (tsA < tsB) \/ (tsA = tsB /\ cA < cB)

Owned(ts, t, seed) == [ts |-> ts, owner |-> t, next |-> seed, limit |-> PhaseSize]
SharedEpoch(ts, seed) ==
    [ts |-> ts, owner |-> Shared, next |-> PhaseSize + seed, limit |-> CntSize]

-----------------------------------------------------------------------------

Init ==
    /\ chain     = <<[ts |-> -1, owner |-> Shared, next |-> 0, limit |-> 0]>>
    /\ pc        = [t \in Threads |-> "Idle"]
    /\ callNum   = [t \in Threads |-> 0]
    /\ held      = [t \in Threads |-> 1]
    /\ seen      = [t \in Threads |-> 1]
    /\ now       = [t \in Threads |-> 0]
    /\ cnt       = [t \in Threads |-> 0]
    /\ completed = {}
    /\ exhausted = {}
    /\ rejected  = {}
    /\ hbBefore  = [c \in CallIds |-> {}]
    /\ fresh     = TRUE
    /\ faultsOk  = TRUE
    /\ slot      = [c \in CallIds |-> <<0, 0>>]
    /\ resMsb    = [c \in CallIds |-> 0]
    /\ resLsb    = [c \in CallIds |-> 0]

Goto(t, label) == pc' = [pc EXCEPT ![t] = label]

\* The call is over: forget its locals, so equal states are recognised as equal
Finish(t) ==
    /\ Goto(t, "Idle")
    /\ held' = [held EXCEPT ![t] = 1]
    /\ seen' = [seen EXCEPT ![t] = 1]
    /\ now'  = [now  EXCEPT ![t] = 0]
    /\ cnt'  = [cnt  EXCEPT ![t] = 0]

Invoke(t) ==
    /\ pc[t] = "Idle"
    /\ callNum[t] < MaxCallsPerThread
    /\ callNum'  = [callNum EXCEPT ![t] = @ + 1]
    /\ hbBefore' = [hbBefore EXCEPT ![<<t, callNum[t] + 1>>] = completed]
    /\ Goto(t, "LoadEpoch")
    /\ UNCHANGED <<chain, held, seen, now, cnt, outcomes, faultsOk, results>>

LoadEpoch(t) ==
    /\ pc[t] = "LoadEpoch"
    /\ held' = [held EXCEPT ![t] = Current]
    /\ Goto(t, "ReadClock")
    /\ UNCHANGED <<chain, callNum, seen, now, cnt, outcomes, hbBefore, faultsOk, results>>

\* Adversarial clock: negative, frozen, backward, forward, and out of range
ReadClock(t) ==
    /\ pc[t] = "ReadClock"
    /\ \E raw \in (-1)..(MaxTs + 1): now' = [now EXCEPT ![t] = raw]
    /\ Goto(t, "Dispatch")
    /\ UNCHANGED <<chain, callNum, held, seen, cnt, outcomes, hbBefore, faultsOk, results>>

\* Reads only immutable epoch fields
Dispatch(t) ==
    /\ pc[t] = "Dispatch"
    /\ LET e == chain[held[t]]
       IN Goto(t, IF now[t] > e.ts THEN "Reload"
                  ELSE IF e.owner = t THEN "OwnerLoad"
                  ELSE IF e.owner = Shared THEN "FetchAdd"
                  ELSE "Reload")
    /\ UNCHANGED <<chain, callNum, held, seen, now, cnt, outcomes, hbBefore, faultsOk, results>>

OwnerLoad(t) ==
    /\ pc[t] = "OwnerLoad"
    /\ LET e == chain[held[t]]
       IN /\ cnt' = [cnt EXCEPT ![t] = e.next]
          /\ Goto(t, IF e.next < e.limit THEN "OwnerStore" ELSE "Reload")
    /\ UNCHANGED <<chain, callNum, held, seen, now, outcomes, hbBefore, faultsOk, results>>

OwnerStore(t) ==
    /\ pc[t] = "OwnerStore"
    /\ chain' = [chain EXCEPT ![held[t]].next = cnt[t] + 1]
    /\ Goto(t, "Return")
    /\ UNCHANGED <<callNum, held, seen, now, cnt, outcomes, hbBefore, faultsOk, results>>

FetchAdd(t) ==
    /\ pc[t] = "FetchAdd"
    /\ LET e == chain[held[t]]
       IN /\ cnt'   = [cnt EXCEPT ![t] = e.next]
          /\ chain' = [chain EXCEPT ![held[t]].next = @ + 1]
          /\ Goto(t, IF e.next < e.limit THEN "Return" ELSE "Reload")
    /\ UNCHANGED <<callNum, held, seen, now, outcomes, hbBefore, faultsOk, results>>

\* Slow path: re-read the newest epoch and decide what must follow it
Reload(t) ==
    /\ pc[t] = "Reload"
    /\ LET cid == <<t, callNum[t]>>
           e   == chain[Current]
       IN IF now[t] > MaxTs THEN
             /\ rejected' = rejected \cup {cid}
             /\ faultsOk' = (faultsOk /\ now[t] = MaxTs + 1)
             /\ Finish(t)
             /\ UNCHANGED <<chain, completed, exhausted>>
          ELSE IF Clamp(now[t]) <= e.ts /\ e.owner = Shared /\ e.next < e.limit THEN
             /\ held' = [held EXCEPT ![t] = Current]
             /\ Goto(t, "FetchAdd")
             /\ UNCHANGED <<chain, seen, now, cnt, outcomes, faultsOk>>
          ELSE IF Clamp(now[t]) <= e.ts /\ e.owner = Shared /\ e.ts = MaxTs THEN
             \* The terminal epoch's counter returns to its limit, so retries never wrap it
             /\ chain' = [chain EXCEPT ![Current].next = e.limit]
             /\ exhausted' = exhausted \cup {cid}
             /\ faultsOk'  = (faultsOk /\ now[t] <= MaxTs /\ e.ts = MaxTs /\ e.next >= CntSize)
             /\ Finish(t)
             /\ UNCHANGED <<completed, rejected>>
          ELSE
             /\ seen' = [seen EXCEPT ![t] = Current]
             /\ Goto(t, "Append")
             /\ UNCHANGED <<chain, held, now, cnt, outcomes, faultsOk>>
    /\ UNCHANGED <<callNum, hbBefore, results>>

\* compareAndSet(current, seen, successor). Indexes never repeat, so no ABA.
AppendEpoch(t) ==
    /\ pc[t] = "Append"
    /\ IF seen[t] # Current THEN
          /\ Goto(t, "Reload")
          /\ UNCHANGED <<chain, held>>
       ELSE
          /\ LET e == chain[Current]
                 n == Clamp(now[t])
             IN \E seed \in 0..SeedMax:
                  IF n > e.ts THEN
                     /\ chain' = Append(chain, Owned(n, t, seed))
                     /\ Goto(t, "OwnerLoad")
                  ELSE IF e.owner # Shared THEN
                     /\ chain' = Append(chain, SharedEpoch(e.ts, seed))
                     /\ Goto(t, "FetchAdd")
                  ELSE
                     /\ chain' = Append(chain, Owned(e.ts + 1, t, seed))
                     /\ Goto(t, "OwnerLoad")
          /\ held' = [held EXCEPT ![t] = Current + 1]
    /\ UNCHANGED <<callNum, seen, now, cnt, outcomes, hbBefore, faultsOk, results>>

Return(t) ==
    /\ pc[t] = "Return"
    /\ LET cid == <<t, callNum[t]>>
           ts  == chain[held[t]].ts
       IN \E rand \in 0..(RandSize - 1):
            /\ resMsb' = [resMsb EXCEPT ![cid] = PackMsb(ts, cnt[t])]
            /\ resLsb' = [resLsb EXCEPT ![cid] = PackLsb(cnt[t], rand)]
            /\ slot'   = [slot   EXCEPT ![cid] = <<ts, cnt[t]>>]
            /\ fresh'  = (fresh /\ ts >= Clamp(now[t]) /\ ts <= MaxTs)
            /\ completed' = completed \cup {cid}
    /\ Finish(t)
    /\ UNCHANGED <<chain, callNum, exhausted, rejected, hbBefore, faultsOk>>

Step(t) ==
    \/ LoadEpoch(t) \/ ReadClock(t) \/ Dispatch(t) \/ OwnerLoad(t)
    \/ OwnerStore(t) \/ FetchAdd(t) \/ Reload(t) \/ AppendEpoch(t) \/ Return(t)

Done ==
    /\ \A t \in Threads: pc[t] = "Idle" /\ callNum[t] = MaxCallsPerThread
    /\ UNCHANGED vars

Next == (\E t \in Threads: Invoke(t) \/ Step(t)) \/ Done

Spec == Init /\ [][Next]_vars /\ \A t \in Threads: WF_vars(Step(t))

-----------------------------------------------------------------------------

TypeOK ==
    /\ \A i \in 1..Len(chain):
         /\ chain[i].ts \in (-1)..MaxTs
         /\ chain[i].owner \in Threads \cup {Shared}
         /\ chain[i].next \in 0..(chain[i].limit + Cardinality(Threads))
         /\ chain[i].limit \in {0, PhaseSize, CntSize}
    /\ pc \in [Threads -> {"Idle", "LoadEpoch", "ReadClock", "Dispatch", "OwnerLoad",
                           "OwnerStore", "FetchAdd", "Reload", "Append", "Return"}]
    /\ callNum \in [Threads -> 0..MaxCallsPerThread]
    /\ held \in [Threads -> 1..Len(chain)]
    /\ seen \in [Threads -> 1..Len(chain)]
    /\ now \in [Threads -> (-1)..(MaxTs + 1)]
    /\ completed \subseteq CallIds
    /\ exhausted \subseteq CallIds
    /\ rejected \subseteq CallIds

\* The chain is strictly ordered by (timestamp, kind)
ChainOrdered ==
    \A i \in 1..(Len(chain) - 1):
        \/ chain[i].ts < chain[i + 1].ts
        \/ /\ chain[i].ts = chain[i + 1].ts
           /\ chain[i].owner # Shared
           /\ chain[i + 1].owner = Shared

OutcomeDisjointness ==
    /\ completed \cap exhausted = {}
    /\ completed \cap rejected = {}
    /\ exhausted \cap rejected = {}

DecodedTs(c)  == resMsb[c] \div (16 * CntHiSize)
DecodedCnt(c) ==
    (resMsb[c] % CntHiSize) * CntLoSize + ((resLsb[c] \div RandSize) % CntLoSize)

Rfc9562Structure ==
    \A c \in completed:
        /\ slot[c] = <<DecodedTs(c), DecodedCnt(c)>>
        /\ DecodedTs(c) \in 0..MaxTs
        /\ (resMsb[c] \div CntHiSize) % 16 = 7
        /\ resLsb[c] \div (CntLoSize * RandSize) = 2

\* A forward clock jump is visible in the very call that observed it
Freshness == fresh

\* Calls are rejected only for an out-of-range clock, and exhausted only at the very end
FaultsJustified == faultsOk

GlobalUniqueness ==
    \A a, b \in completed:
        (a # b) => (resMsb[a] # resMsb[b] \/ resLsb[a] # resLsb[b])

GlobalRealTimeLinearizability ==
    \A a, b \in completed:
        (a \in hbBefore[b]) => UuidLt(resMsb[a], resLsb[a], resMsb[b], resLsb[b])

BitPackingOrderPreserving ==
    \A a, b \in completed:
        SlotLt(slot[a][1], slot[a][2], slot[b][1], slot[b][2])
            => UuidLt(resMsb[a], resLsb[a], resMsb[b], resLsb[b])

\* Only an epoch's owner ever changes an owned epoch's counter
OwnerExclusive ==
    [][\A i \in 1..Len(chain):
          (chain[i].owner # Shared /\ chain'[i].next # chain[i].next)
              => (pc[chain[i].owner] = "OwnerStore" /\ held[chain[i].owner] = i)]_vars

ChainAppendOnly ==
    [][/\ Len(chain') >= Len(chain)
       /\ \A i \in 1..Len(chain):
            /\ chain'[i].ts = chain[i].ts
            /\ chain'[i].owner = chain[i].owner
            /\ \/ chain'[i].next >= chain[i].next
               \/ chain'[i].next >= chain[i].limit]_vars

EventualOutcome ==
    \A t \in Threads, k \in 1..MaxCallsPerThread:
        (pc[t] # "Idle" /\ callNum[t] = k)
            ~> (<<t, k>> \in (completed \cup exhausted \cup rejected))

=============================================================================
