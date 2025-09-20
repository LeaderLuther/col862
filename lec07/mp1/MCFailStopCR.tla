------------------------------ MODULE MCFailStopCR ------------------------------------
EXTENDS FailStopCR, FiniteSets, TLC

LimitedMsgs == \A s \in SERVERS: Len(srvReqs[s]) <= 2
=============================================================================