from test11 import *
from third import cubic
from casesdeep import deep
def verify11(S,cache=False):
 import certpivot,high9,innerlast,last3,d3
 certpivot.tests();high9.test();innerlast.check_inner();last3.last();d3.run()
 deep(S)
 seek(*orb(*later()),S)
 cnt=Counter()
 for seq in patterns():
  out=open('rur'+''.join(map(str,seq))+'.txt').read() if cache else raw(seq)
  for F,y,T,e in gen(seq,out):
   if T.degree()!=12:
    assert y[8]==1 and y[10]==1 and y[9]==0 and T.degree()==4
    cnt['deep']+=1;continue
   assert T(0)!=0
   if F.degree() in (1,2,9,11):
    cnt['small']+=1
    seek(*orb(F,y,T),S)
    continue
   assert generic(F,y,T,e)
   if y[9]==y[10]:cubic(y,4)
   cubic(y,10)
   cnt['generic']+=1
  print(seq,cnt)
 assert cnt=={'small':39,'generic':58,'deep':1}
