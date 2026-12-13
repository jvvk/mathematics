p='reproduce.py'
s=open(p).read().split("if __name__")[0]
s+="""
def finish(a):
 left=fresh(a)
 assert left==[2,3,4,10,12,13,17] or left==[2,3,4,10,12,13]
 assert 17 not in left
 from final11 import verify11
 from probe import Js
 with open('order11.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  V={i:[t for c,t in a['S'] if any(t[:3]) and all(t[k-7]==c for k in Js[i])] for i in (3,4,10)}
  verify11(V)
 passed('7, three sets starting at 11')
 from exceptional import check12
 with open('exceptional.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  check12()
 passed('7, index 12 at prime 17')
 assert [i for i in left if i not in [3,4,10,12]]==[2,13]
 passed('7, frontier is indices 2 and 13')
if __name__=='__main__':finish(old())
"""
s=s.replace("assert left==[2,3,4,10,12,13,17] or left==[2,3,4,10,12,13]","assert left==[2,3,4,10,12,13]")
open(p,'w').write(s)
