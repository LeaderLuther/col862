------------------------------ MODULE AddFailStopCR ------------------------------------
(* Chain Replication with Fail-Stop Failures and Dynamic Server Addition *)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANT VALS
CONSTANT NIL
CONSTANT INITVAL
CONSTANT INITTAIL        \* Initial number of servers (constant)
ASSUME INITVAL \in VALS
ASSUME INITTAIL \in Nat /\ INITTAIL > 0

CONSTANTS RID, WID
ASSUME RID \cap WID = {}

INITHEAD == 1

VARIABLE srvVals,       \* Current value at each server
         srvReqs,       \* Sequence of requests at each server
         srvReplied,    \* Reqs may not be idempotent. Track replied
         resps,         \* Sequence of responses
         reqs,          \* Set of requests. Just for proving equivalence
         failed,        \* Set of failed servers
         head,          \* Current head server
         tail,          \* Current tail server
         TAIL           \* Current maximum server number (variable)

SERVERS == 1..TAIL      \* Dynamic set based on current TAIL value

RdReq == [id: RID]
WrReq == [id: WID, v: VALS]
RdRes == [id: RID, v: VALS]
WrRes == [id: WID]
Req == RdReq \cup WrReq
Res == RdRes \cup WrRes

ActiveServers == SERVERS \ failed

FSCRTypeOK ==
    /\ srvVals \in [SERVERS -> VALS]
    /\ srvReqs \in [SERVERS -> Seq(Req)]
    /\ srvReplied \in [SERVERS -> [r: SUBSET RID, w: SUBSET WID]]
    /\ resps \in Seq(Res)
    /\ reqs \subseteq Req
    /\ failed \subseteq SERVERS
    /\ head \in SERVERS
    /\ tail \in SERVERS
    /\ head \notin failed
    /\ tail \notin failed
    /\ head <= tail
    /\ TAIL \in Nat
    /\ TAIL >= INITTAIL     \* TAIL can only grow from initial value

-----------------------------------------------------------------------------

FSCRInit ==
    /\ srvVals = [s \in 1..INITTAIL |-> INITVAL]
    /\ srvReqs = [s \in 1..INITTAIL |-> <<>>]
    /\ srvReplied = [s \in 1..INITTAIL |-> [r |-> {}, w |-> {}]]
    /\ resps = <<>>
    /\ reqs = {}
    /\ failed = {}
    /\ head = INITHEAD
    /\ tail = INITTAIL
    /\ TAIL = INITTAIL

\* Helper function to find next active server
NextActiveServer(s) ==
    IF s >= tail THEN NIL
    ELSE 
        LET S == { n \in s+1..tail :
                      n \notin failed /\
                      (\A m \in s+1..n-1 : m \in failed) }
        IN IF S = {} 
              THEN NIL
              ELSE CHOOSE n \in S : TRUE


\* Helper function to find previous active server
PrevActiveServer(s) ==
    IF s <= 1 THEN NIL
    ELSE 
        LET S == { n \in 1..s-1 :
                      n \notin failed /\
                      (\A m \in n+1..s-1 : m \in failed) }
        IN IF S = {} 
              THEN NIL
              ELSE CHOOSE n \in S : TRUE


IssueRead(rid) ==
    /\ ActiveServers # {}
    /\ LET op == [id |-> rid] IN
       /\ reqs' = reqs \cup {op}
       /\ srvReqs' = [srvReqs EXCEPT ![tail] = Append(@, op)]
       /\ UNCHANGED <<srvVals, srvReplied, resps, failed, head, tail, TAIL>>
    
IssueWrite(wid) ==
    /\ ActiveServers # {}
    /\ \E v \in VALS:
        LET op == [id |-> wid, v |-> v] IN
        /\ reqs' = reqs \cup {op}
        /\ srvReqs' = [srvReqs EXCEPT ![head] = Append(@, op)]
        /\ UNCHANGED <<srvVals, srvReplied, resps, failed, head, tail, TAIL>>

DropRead(op, s) ==
    /\ s \notin failed
    /\ op.id \in RID 
    /\ op.id \in srvReplied[s].r
    /\ srvReqs' = [srvReqs EXCEPT ![s] = Tail(@)]
    /\ UNCHANGED <<srvVals, resps, srvReplied, reqs, failed, head, tail, TAIL>>

DropWrite(op, s) ==
    /\ s \notin failed
    /\ op.id \in WID 
    /\ op.id \in srvReplied[s].w
    /\ srvReqs' = [srvReqs EXCEPT ![s] = Tail(@)]
    /\ UNCHANGED <<srvVals, resps, srvReplied, reqs, failed, head, tail, TAIL>>

ServerReads(op, s) == 
    /\ s \notin failed
    /\ op.id \in RID
    /\ op.id \notin srvReplied[s].r
    /\ srvReplied' = [srvReplied EXCEPT ![s] = [@ EXCEPT !.r = @ \union {op.id}]]
    /\ resps' = Append(resps, [id |-> op.id, v |-> srvVals[s]])
    /\ UNCHANGED <<srvVals, srvReqs, reqs, failed, head, tail, TAIL>>

ServerWrites(op, s) ==
    /\ s \notin failed
    /\ op.id \in WID
    /\ op.id \notin srvReplied[s].w
    /\ srvReplied' = [srvReplied EXCEPT ![s] = [@ EXCEPT !.w = @ \union {op.id}]]
    /\ srvVals' = [srvVals EXCEPT ![s] = op.v]
    /\ LET nextServer == NextActiveServer(s) IN
       \/ /\ nextServer = NIL  \* s is the tail
          /\ resps' = Append(resps, [id |-> op.id])
          /\ srvReqs' = srvReqs
       \/ /\ nextServer # NIL
          /\ srvReqs' = [srvReqs EXCEPT ![nextServer] = Append(@, op)]
          /\ resps' = resps
    /\ UNCHANGED <<reqs, failed, head, tail, TAIL>>

\* Declare TailPending as recursive
RECURSIVE TailPending(_, _)

\* Helper to filter pending requests for the tail
TailPending(seq, replied) ==
    IF seq = <<>>
    THEN <<>>
    ELSE LET op == Head(seq) IN
         LET rest == Tail(seq) IN
         IF ( (op.id \in RID /\ op.id \notin replied.r)
              \/ (op.id \in WID /\ op.id \notin replied.w) )
         THEN <<op>> \o TailPending(rest, replied)
         ELSE TailPending(rest, replied)

\* Helper to get all IDs from a sequence of operations
RECURSIVE GetAllIds(_, _)
GetAllIds(seq, idType) ==
    IF seq = <<>>
    THEN {}
    ELSE LET op == Head(seq) IN
         LET rest == Tail(seq) IN
         LET restIds == GetAllIds(rest, idType) IN
         IF idType = "read" /\ op.id \in RID
         THEN {op.id} \cup restIds
         ELSE IF idType = "write" /\ op.id \in WID  
         THEN {op.id} \cup restIds
         ELSE restIds

ServerFails(s) ==
    /\ s \notin failed
    /\ s \in SERVERS
    /\ failed' = failed \cup {s}
    /\ ( \* --- Case 1: head fails ---
         ( s = head
           /\ LET newHead == NextActiveServer(s) IN
              /\ newHead # NIL
              /\ head' = newHead
              /\ tail' = tail
              /\ srvReqs' = [srvReqs EXCEPT ![newHead] = @ \o srvReqs[s]]
              /\ srvReplied' = srvReplied
              /\ srvVals' = srvVals  \* No state transfer needed for head
         )
         \/
         \* --- Case 2: tail fails ---
         ( s = tail
           /\ LET prevServer == PrevActiveServer(s) IN
              /\ prevServer # NIL
              /\ LET tailPending == TailPending(srvReqs[s], srvReplied[s]) IN
                 LET readIds == GetAllIds(tailPending, "read") IN
                 LET writeIds == GetAllIds(tailPending, "write") IN
                 /\ tail' = prevServer
                 /\ head' = head
                 /\ srvReqs' = [srvReqs EXCEPT ![prevServer] = tailPending \o @]
                 /\ srvReplied' = [srvReplied EXCEPT ![prevServer] =
                                   [@ EXCEPT
                                     !.r = srvReplied[tail].r,
                                     !.w = @ \ writeIds ]]
                 /\ srvVals' = [srvVals EXCEPT ![prevServer] = srvVals[s]]  \* STATE TRANSFER
         )
         \/
         \* --- Case 3: middle server fails ---
         ( s # head /\ s # tail
           /\ LET nextServer == NextActiveServer(s) IN
              /\ nextServer # NIL
              /\ head' = head
              /\ tail' = tail
              /\ srvReqs' = [srvReqs EXCEPT ![nextServer] = @ \o srvReqs[s]]
              /\ srvReplied' = srvReplied
              /\ srvVals' = srvVals  \* No state transfer needed for middle server
         )
       )
    /\ UNCHANGED <<resps, reqs, TAIL>>

\* Helper to filter read requests from a sequence
RECURSIVE FilterReads(_, _)
FilterReads(seq, replied) ==
    IF seq = <<>>
    THEN <<>>
    ELSE LET op == Head(seq) IN
         LET rest == Tail(seq) IN
         IF op.id \in RID /\ op.id \notin replied.r
         THEN <<op>> \o FilterReads(rest, replied)
         ELSE FilterReads(rest, replied)

\* Helper to filter non-read requests from a sequence  
RECURSIVE FilterNonReads(_, _)
FilterNonReads(seq, replied) ==
    IF seq = <<>>
    THEN <<>>
    ELSE LET op == Head(seq) IN
         LET rest == Tail(seq) IN
         IF op.id \in WID /\ op.id \notin replied.w
         THEN <<op>> \o FilterNonReads(rest, replied)
         ELSE FilterNonReads(rest, replied)

\* Add a new server after the current tail
ServerSingleAdd ==
    /\ ActiveServers # {}                           \* Must have active servers
    /\ LET newServer == TAIL + 1 IN
       LET readRequests == FilterReads(srvReqs[tail], srvReplied[tail]) IN
       LET nonReadRequests == FilterNonReads(srvReqs[tail], srvReplied[tail]) IN
       LET readIds == GetAllIds(readRequests, "read") IN
       /\ \* Expand TAIL to include new server
          TAIL' = newServer
       /\ \* Update tail pointer to new server
          tail' = newServer
       /\ \* Create new functions with extended domains
          srvVals' = [s \in 1..newServer |-> 
                        IF s = newServer THEN srvVals[tail] 
                        ELSE srvVals[s]]
       /\ srvReqs' = [s \in 1..newServer |-> 
                        IF s = newServer THEN readRequests
                        ELSE IF s = tail THEN nonReadRequests
                        ELSE srvReqs[s]]
       /\ srvReplied' = [s \in 1..newServer |-> 
                           IF s = newServer THEN [r |-> srvReplied[tail].r, w |-> srvReplied[tail].w]
                           ELSE IF s = tail THEN [r |-> {}, w |-> srvReplied[s].w]
                           ELSE srvReplied[s]]
    /\ UNCHANGED <<resps, reqs, failed, head>>

\* Tail fails while new server is being added - replace tail atomically
TailFailsDuringAdd ==
    /\ ActiveServers # {}                           \* Must have active servers
    /\ tail \notin failed                           \* Current tail is not failed yet
    /\ LET newServer == TAIL + 1 IN
       LET tailPending == TailPending(srvReqs[tail], srvReplied[tail]) IN
       /\ \* Mark current tail as failed
          failed' = failed \cup {tail}
       /\ \* Expand TAIL and set new tail
          TAIL' = newServer
       /\ tail' = newServer
       /\ \* If failing tail was also head, update head too
          head' = IF tail = head THEN newServer ELSE head
       /\ \* Create new server with state from failed tail
          srvVals' = [s \in 1..newServer |-> 
                        IF s = newServer THEN srvVals[tail]
                        ELSE srvVals[s]]
       /\ \* Move ALL pending requests from failed tail to new server
          srvReqs' = [s \in 1..newServer |-> 
                        IF s = newServer THEN tailPending
                        ELSE srvReqs[s]]
       /\ \* Transfer reply tracking to new server
          srvReplied' = [s \in 1..newServer |-> 
                           IF s = newServer THEN [r |-> srvReplied[tail].r, w |-> srvReplied[tail].w]
                           ELSE srvReplied[s]]
    /\ UNCHANGED <<resps, reqs>>

\* Add two new servers simultaneously after the current tail
ServerDoubleAdd ==
    /\ ActiveServers # {}                           \* Must have active servers
    /\ LET newServer1 == TAIL + 1 IN
       LET newServer2 == TAIL + 2 IN
       LET readRequests == FilterReads(srvReqs[tail], srvReplied[tail]) IN
       LET nonReadRequests == FilterNonReads(srvReqs[tail], srvReplied[tail]) IN
       LET readIds == GetAllIds(readRequests, "read") IN
       /\ \* Expand TAIL to include both new servers
          TAIL' = newServer2
       /\ \* Update tail pointer to second new server
          tail' = newServer2
       /\ \* Create new functions with both servers
          srvVals' = [s \in 1..newServer2 |-> 
                        IF s = newServer1 THEN srvVals[tail]     \* First new server gets current state
                        ELSE IF s = newServer2 THEN srvVals[tail] \* Second new server gets current state
                        ELSE srvVals[s]]
       /\ \* Move read requests to new tail (server2), keep writes at old tail
          srvReqs' = [s \in 1..newServer2 |-> 
                        IF s = newServer2 THEN readRequests      \* New tail gets reads
                        ELSE IF s = tail THEN nonReadRequests    \* Old tail keeps writes
                        ELSE IF s = newServer1 THEN <<>>         \* First new server starts empty
                        ELSE srvReqs[s]]
       /\ \* Transfer reply tracking appropriately
          srvReplied' = [s \in 1..newServer2 |-> 
                           IF s = newServer2 THEN [r |-> srvReplied[tail].r, w |-> srvReplied[tail].w]
                           ELSE IF s = newServer1 THEN [r |-> {}, w |-> srvReplied[tail].w]
                           ELSE IF s = tail THEN [r |-> {}, w |-> srvReplied[s].w]
                           ELSE srvReplied[s]]
    /\ UNCHANGED <<resps, reqs, failed, head>>

FSCRNext ==
    \/ \E rid \in RID :
       /\ \A r \in reqs : r.id # rid
       /\ IssueRead(rid)
    \/ \E wid \in WID :
       /\ \A r \in reqs : r.id # wid
       /\ IssueWrite(wid)
    \/ \E s \in SERVERS:
       /\ s \notin failed
       /\ Len(srvReqs[s]) > 0
       /\ LET o == Head(srvReqs[s]) IN
          \/ DropRead(o, s)
          \/ DropWrite(o, s)
          \/ ServerReads(o, s)
          \/ ServerWrites(o, s)
    \/ \E s \in SERVERS: 
        /\ s \in ActiveServers
        /\ ActiveServers \ {s} # {}
        /\ ServerFails(s)
    \/ ServerSingleAdd
    \/ TailFailsDuringAdd
    \/ ServerDoubleAdd
    
-----------------------------------------------------------------------------
\* Safety Properties

\* Read consistency: reads return the most recent committed write
ReadConsistency ==
    \A i \in DOMAIN resps :
        resps[i].id \in RID =>
            \E j \in 1..i :
                \/ /\ \A k \in 1..i : resps[k].id \notin WID
                   /\ resps[i].v = INITVAL
                \/ /\ resps[j].id \in WID
                   /\ \A k \in j+1..i : resps[k].id \notin WID
                   /\ \E req \in reqs : 
                        req.id = resps[j].id /\ resps[i].v = req.v

\* Head and tail are correctly identified
HeadTailCorrect ==
    /\ head = CHOOSE s \in ActiveServers : \A s2 \in ActiveServers : s <= s2
    /\ tail = CHOOSE s \in ActiveServers : \A s2 \in ActiveServers : s >= s2

-----------------------------------------------------------------------------
\* Liveness Property

EventualResponse ==
    \A req \in Req :
        <> (\E i \in DOMAIN resps : resps[i].id = req.id)

FSCRSpec ==
    FSCRInit
    /\ [][FSCRNext]_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail, TAIL>>
    /\ WF_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail, TAIL>>(FSCRNext)

THEOREM FSCRSpec => [] FSCRTypeOK

-----------------------------------------------------------------------------
\* Refinement Mapping to Single Server (SS)

(* The single server value is the value at the tail server *)
ss_val == srvVals[tail]

(* The requests are directly mapped *)
ss_reqs == reqs

(* The single server accepted tracking matches the latest accepted requests *)
(* A request is considered accepted if it has been replied to by tail *)
ss_accepted == srvReplied[tail]

(* The responses are directly mapped *)
ss_resps == resps
SS == INSTANCE SS WITH 
    reqs <- ss_reqs,
    val <- ss_val, 
    accepted <- ss_accepted,
    resps <- ss_resps

SSS == SS!SSSpec

THEOREM FailStopCRRefinesSS == FSCRSpec => SS!SSSpec

=============================================================================