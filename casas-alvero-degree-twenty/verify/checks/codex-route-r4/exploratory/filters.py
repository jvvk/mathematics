from seek11 import *
for i,V in sv().items():
 print(i,'deep',len([t for t in V if t[0]==t[1]==t[3] and t[2]==0]),'all eq',len([t for t in V if t[0]==t[1]==t[3] and t[2]==0 and all(t[k-7]==t[0] for k in [13,18] if k not in Js[i])]))
