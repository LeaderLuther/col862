------------------------------ MODULE MCAddFailStopCR ------------------------------------
EXTENDS AddFailStopCR, FiniteSets, TLC

LimitedMsgs == \A s \in SERVERS: Len(srvReqs[s]) <= 2
LimitedTail == TAIL <= 3
=============================================================================