------------------------------ MODULE EpochFaa ------------------------------
(*
 * Bounded TLA+ model of
 * com.standardapplied.uuidv7.entries.claude_epoch_faa.EpochFaaUuidV7Factory.
 *
 * Each shared-memory access in Generator.allocate/advance is its own step, so
 * a thread can stall between reading `current` and incrementing that epoch's
 * counter while other threads replace the epoch:
 *   Invoke       records which calls have already returned (real-time order)
 *   ReadClock    adversarial clock: negative, frozen, backward, too large
 *   LoadCurrent  volatile read of `current`
 *   FetchAdd     getAndAdd on the loaded epoch, which may be superseded
 *   CasCurrent   compareAndSet of `current` to a freshly seeded epoch
 *   Return       the UUID is handed to the caller
 *
 * Epochs are named by timestamp. That is faithful because `current` only
 * moves to a larger timestamp, so at most one epoch is ever installed per
 * timestamp. AtMostOneEpochPerTimestamp checks it.
 *
 * Not modelled: bit packing, the 32 random bits (they are below the counter
 * and cannot affect the order of distinct slots), and the Java memory model
 * (`current` is volatile and VarHandle getAndAdd/compareAndSet are volatile
 * accesses, so the steps are sequentially consistent).
 *)
EXTENDS Integers, FiniteSets

CONSTANTS Threads, MaxCalls, MaxTs, MaxCnt, SeedMax

ASSUME SeedMax < MaxCnt

Calls == Threads \X (1..MaxCalls)

VARIABLES
    current,   \* timestamp of the installed epoch, -1 initially
    nextCnt,   \* [timestamp -> next counter of that epoch]
    installs,  \* [timestamp -> number of times an epoch was installed]
    pc, callNum, now, loaded, target,
    slot,      \* [thread -> <<ts, counter>>] allocated but not yet returned
    result,    \* [call -> <<ts, counter>>] for calls in `returned`
    returned, rejected, exhausted,
    before     \* [call -> calls that had returned when it was invoked]

vars == <<current, nextCnt, installs, pc, callNum, now, loaded, target, slot,
          result, returned, rejected, exhausted, before>>

Me(t) == <<t, callNum[t]>>
Lt(a, b) == a[1] < b[1] \/ (a[1] = b[1] /\ a[2] < b[2])

Init ==
    /\ current = -1
    /\ nextCnt = [e \in -1..MaxTs |-> 0]
    /\ installs = [e \in 0..MaxTs |-> 0]
    /\ pc = [t \in Threads |-> "Idle"]
    /\ callNum = [t \in Threads |-> 0]
    /\ now = [t \in Threads |-> 0]
    /\ loaded = [t \in Threads |-> -1]
    /\ target = [t \in Threads |-> 0]
    /\ slot = [t \in Threads |-> <<0, 0>>]
    /\ result = [c \in Calls |-> <<0, 0>>]
    /\ returned = {}
    /\ rejected = {}
    /\ exhausted = {}
    /\ before = [c \in Calls |-> {}]

Invoke(t) ==
    /\ pc[t] = "Idle"
    /\ callNum[t] < MaxCalls
    /\ callNum' = [callNum EXCEPT ![t] = @ + 1]
    /\ before' = [before EXCEPT ![<<t, callNum[t] + 1>>] = returned]
    /\ pc' = [pc EXCEPT ![t] = "ReadClock"]
    /\ UNCHANGED <<current, nextCnt, installs, now, loaded, target, slot,
                   result, returned, rejected, exhausted>>

ReadClock(t) ==
    /\ pc[t] = "ReadClock"
    /\ \E raw \in -1..(MaxTs + 1):
         IF raw > MaxTs
         THEN /\ rejected' = rejected \cup {Me(t)}
              /\ pc' = [pc EXCEPT ![t] = "Idle"]
              /\ UNCHANGED now
         ELSE /\ now' = [now EXCEPT ![t] = IF raw < 0 THEN 0 ELSE raw]
              /\ pc' = [pc EXCEPT ![t] = "LoadCurrent"]
              /\ UNCHANGED rejected
    /\ UNCHANGED <<current, nextCnt, installs, callNum, loaded, target, slot,
                   result, returned, exhausted, before>>

LoadCurrent(t) ==
    /\ pc[t] = "LoadCurrent"
    /\ loaded' = [loaded EXCEPT ![t] = current]
    /\ IF now[t] <= current
       THEN /\ pc' = [pc EXCEPT ![t] = "FetchAdd"]
            /\ UNCHANGED target
       ELSE /\ target' = [target EXCEPT ![t] = now[t]]
            /\ pc' = [pc EXCEPT ![t] = "CasCurrent"]
    /\ UNCHANGED <<current, nextCnt, installs, callNum, now, slot, result,
                   returned, rejected, exhausted, before>>

FetchAdd(t) ==
    /\ pc[t] = "FetchAdd"
    /\ LET e == loaded[t]
           c == nextCnt[e]
       IN /\ nextCnt' = [nextCnt EXCEPT ![e] = c + 1]
          /\ IF c <= MaxCnt
             THEN /\ slot' = [slot EXCEPT ![t] = <<e, c>>]
                  /\ pc' = [pc EXCEPT ![t] = "Return"]
                  /\ UNCHANGED <<target, exhausted>>
             ELSE IF e = MaxTs
             THEN /\ exhausted' = exhausted \cup {Me(t)}
                  /\ pc' = [pc EXCEPT ![t] = "Idle"]
                  /\ UNCHANGED <<slot, target>>
             ELSE /\ target' = [target EXCEPT ![t] = e + 1]
                  /\ pc' = [pc EXCEPT ![t] = "CasCurrent"]
                  /\ UNCHANGED <<slot, exhausted>>
    /\ UNCHANGED <<current, installs, callNum, now, loaded, result, returned,
                   rejected, before>>

CasCurrent(t) ==
    /\ pc[t] = "CasCurrent"
    /\ IF current = loaded[t]
       THEN \E seed \in 0..SeedMax:
              /\ current' = target[t]
              /\ nextCnt' = [nextCnt EXCEPT ![target[t]] = seed]
              /\ installs' = [installs EXCEPT ![target[t]] = @ + 1]
       ELSE UNCHANGED <<current, nextCnt, installs>>
    /\ pc' = [pc EXCEPT ![t] = "LoadCurrent"]
    /\ UNCHANGED <<callNum, now, loaded, target, slot, result, returned,
                   rejected, exhausted, before>>

Return(t) ==
    /\ pc[t] = "Return"
    /\ result' = [result EXCEPT ![Me(t)] = slot[t]]
    /\ returned' = returned \cup {Me(t)}
    /\ pc' = [pc EXCEPT ![t] = "Idle"]
    /\ UNCHANGED <<current, nextCnt, installs, callNum, now, loaded, target,
                   slot, rejected, exhausted, before>>

Step(t) == ReadClock(t) \/ LoadCurrent(t) \/ FetchAdd(t) \/ CasCurrent(t) \/ Return(t)

Done ==
    /\ \A t \in Threads: pc[t] = "Idle" /\ callNum[t] = MaxCalls
    /\ UNCHANGED vars

Next == (\E t \in Threads: Invoke(t) \/ Step(t)) \/ Done

Spec == Init /\ [][Next]_vars /\ \A t \in Threads: WF_vars(Step(t))

-----------------------------------------------------------------------------

RealTimeOrder ==
    \A b \in returned: \A a \in before[b]: Lt(result[a], result[b])

Uniqueness ==
    \A a, b \in returned: a # b => result[a] # result[b]

ResultsInRange ==
    \A c \in returned: result[c][1] \in 0..MaxTs /\ result[c][2] \in 0..MaxCnt

\* An allocated slot is never behind the clock value its own call observed.
NeverBehindClock ==
    \A t \in Threads: pc[t] = "Return" => slot[t][1] >= now[t]

AtMostOneEpochPerTimestamp ==
    \A e \in 0..MaxTs: installs[e] <= 1

ExhaustedOnlyAtEnd ==
    exhausted # {} => current = MaxTs /\ nextCnt[MaxTs] > MaxCnt

EpochsOnlyAdvance == [][current' >= current]_vars

EventualOutcome ==
    \A t \in Threads: pc[t] # "Idle" ~> pc[t] = "Idle"

=============================================================================
