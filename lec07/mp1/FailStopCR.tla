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
    /\ \A s \in ActiveServers : \A s2 \in ActiveServers : 
        s < s2 => (\A s3 \in s+1..s2-1 : s3 \in failed)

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
    IF s >= TAIL THEN NIL
    ELSE LET next == CHOOSE n \in s+1..TAIL : 
                        n \notin failed /\ 
                        (\A m \in s+1..n-1 : m \in failed)
         IN IF \E n \in s+1..TAIL : n \notin failed /\ (\A m \in s+1..n-1 : m \in failed)
            THEN next
            ELSE NIL

\* Helper function to find previous active server
PrevActiveServer(s) ==
    IF s <= 1 THEN NIL
    ELSE LET prev == CHOOSE n \in 1..s-1 : 
                        n \notin failed /\ 
                        (\A m \in n+1..s-1 : m \in failed)
         IN IF \E n \in 1..s-1 : n \notin failed /\ (\A m \in n+1..s-1 : m \in failed)
            THEN prev
            ELSE NIL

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

\* Server failure action
ServerFails(s) ==
    /\ s \notin failed
    /\ s \in SERVERS
    /\ failed' = failed \cup {s}
    /\ LET newActiveServers == SERVERS \ failed' IN
       /\ newActiveServers # {}  \* At least one server must remain
       /\ head' = (IF s = head THEN CHOOSE h \in newActiveServers : 
                     \A h2 \in newActiveServers : h <= h2
                   ELSE head)
       /\ tail' = (IF s = tail THEN CHOOSE t \in newActiveServers :
                     \A t2 \in newActiveServers : t >= t2  
                   ELSE tail)
    /\ UNCHANGED <<srvVals, srvReqs, srvReplied, resps, reqs>>

FSCRNext == 
    \/ \E rid \in RID: IssueRead(rid)
    \/ \E wid \in WID: IssueWrite(wid)
    \/ \E s \in SERVERS:
        /\ s \notin failed
        /\ Len(srvReqs[s]) > 0
        /\ LET o == Head(srvReqs[s]) IN
            \/ DropRead(o, s)
            \/ DropWrite(o, s)
            \/ ServerReads(o, s)
            \/ ServerWrites(o, s)
    \/ \E s \in SERVERS: ServerFails(s)

FSCRSpec == FSCRInit /\ [][FSCRNext]_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>

-----------------------------------------------------------------------------
\* Safety Properties

\* Type invariant
THEOREM FSCRSpec => [] FSCRTypeOK

\* Chain consistency: all active servers have consistent values for committed writes
ChainConsistency ==
    \A s1, s2 \in ActiveServers :
        \A wid \in WID :
            /\ wid \in srvReplied[s1].w
            /\ wid \in srvReplied[s2].w
            => srvVals[s1] = srvVals[s2]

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

\* Progress: If there's at least one active server, operations can make progress
CanProgress == 
    ActiveServers # {} =>
        \/ \E rid \in RID : ENABLED IssueRead(rid)
        \/ \E wid \in WID : ENABLED IssueWrite(wid)

\* Chain structure maintained
ChainStructure ==
    \A s1, s2 \in ActiveServers :
        s1 < s2 => \A s3 \in s1+1..s2-1 : s3 \in failed

\* Head and tail are correctly identified
HeadTailCorrect ==
    /\ head = CHOOSE s \in ActiveServers : \A s2 \in ActiveServers : s <= s2
    /\ tail = CHOOSE s \in ActiveServers : \A s2 \in ActiveServers : s >= s2

-----------------------------------------------------------------------------
\* Liveness Properties

\* Weak fairness for all actions
FSCRFairness == 
    /\ \A rid \in RID : WF_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>(IssueRead(rid))
    /\ \A wid \in WID : WF_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>(IssueWrite(wid))
    /\ \A s \in SERVERS : 
        /\ WF_<<srvReplied, srvVals, srvReqs, resps, reqs, failed, head, tail>>(
            \E o \in Req : 
                /\ s \notin failed
                /\ Len(srvReqs[s]) > 0
                /\ o = Head(srvReqs[s])
                /\ (DropRead(o, s) \/ DropWrite(o, s) \/ ServerReads(o, s) \/ ServerWrites(o, s)))

\* Eventually, all issued requests are handled (assuming no more failures)
EventualResponse ==
    \A req \in reqs :
        <>(
            \/ \E i \in DOMAIN resps : 
                /\ resps[i].id = req.id
                /\ (req.id \in RID => resps[i].v \in VALS)
            \/ ActiveServers = {}  \* All servers failed
        )

\* If there are active servers, the system can always serve new requests
AlwaysAvailable ==
    [] (ActiveServers # {} => <> CanProgress)

FSCRLiveSpec == FSCRSpec /\ FSCRFairness

=============================================================================