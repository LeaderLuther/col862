------------------------------ MODULE FailStopCR ------------------------------------
(* Chain Replication with Fail-Stop Failures *)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANT VALS
CONSTANT NIL
CONSTANT INITVAL
ASSUME INITVAL \in VALS

CONSTANTS RID, WID
ASSUME RID \cap WID = {}

CONSTANT TAIL
SERVERS == 1..TAIL
INITHEAD == 1

VARIABLE srvVals,       \* Current value at each server
         srvReqs,       \* Sequence of requests at each server
         srvReplied,    \* Reqs may not be idempotent. Track replied
         resps,         \* Sequence of responses
         reqs,          \* Set of requests. Just for proving equivalence
         failed,        \* Set of failed servers
         head,          \* Current head server
         tail           \* Current tail server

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

-----------------------------------------------------------------------------

FSCRInit ==
    /\ srvVals = [s \in SERVERS |-> INITVAL]
    /\ srvReqs = [s \in SERVERS |-> <<>>]
    /\ srvReplied = [s \in SERVERS |-> [r |-> {}, w |-> {}]]
    /\ resps = <<>>
    /\ reqs = {}
    /\ failed = {}
    /\ head = INITHEAD
    /\ tail = TAIL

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
       /\ UNCHANGED <<srvVals, srvReplied, resps, failed, head, tail>>
    
IssueWrite(wid) ==
    /\ ActiveServers # {}
    /\ \E v \in VALS:
        LET op == [id |-> wid, v |-> v] IN
        /\ reqs' = reqs \cup {op}
        /\ srvReqs' = [srvReqs EXCEPT ![head] = Append(@, op)]
        /\ UNCHANGED <<srvVals, srvReplied, resps, failed, head, tail>>

DropRead(op, s) ==
    /\ s \notin failed
    /\ op.id \in RID 
    /\ op.id \in srvReplied[s].r
    /\ srvReqs' = [srvReqs EXCEPT ![s] = Tail(@)]
    /\ UNCHANGED <<srvVals, resps, srvReplied, reqs, failed, head, tail>>

DropWrite(op, s) ==
    /\ s \notin failed
    /\ op.id \in WID 
    /\ op.id \in srvReplied[s].w
    /\ srvReqs' = [srvReqs EXCEPT ![s] = Tail(@)]
    /\ UNCHANGED <<srvVals, resps, srvReplied, reqs, failed, head, tail>>

ServerReads(op, s) == 
    /\ s \notin failed
    /\ op.id \in RID
    /\ op.id \notin srvReplied[s].r
    /\ srvReplied' = [srvReplied EXCEPT ![s] = [@ EXCEPT !.r = @ \union {op.id}]]
    /\ resps' = Append(resps, [id |-> op.id, v |-> srvVals[s]])
    /\ UNCHANGED <<srvVals, srvReqs, reqs, failed, head, tail>>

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
    /\ UNCHANGED <<reqs, failed, head, tail>>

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
    /\ UNCHANGED <<resps, reqs>>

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
    /\ [][FSCRNext]_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>
    /\ WF_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>(FSCRNext)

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