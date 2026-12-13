from probe import *
from p17m7 import Epoly
from flint import *
def run():
 D=Epoly(19,Js[3],[])
 F=fq_default_ctx(19,3,'a');x=fq_default_poly_ctx(F).gen()
 h=15+16*x+2*x**3+5*x**4
 R=[F.zero()]+[a for a,e in h.roots()]
 assert len(R)==5 and h(F(1)/8)!=0 and [(a,b,c) for a,b,c in product(R,repeat=3) if 15+3*a-b+2*c==0]==[(1,1,1)]
 y=-1+2*x
 assert (5*(y**4-y**12)+2*x*(y**3-y**12)+16*x**3*(y-y**12)).truncate(4)==0
 K=fq_default_ctx(19,2,'t');x=fq_default_poly_ctx(K).gen()
 R=[K.zero()]+[a for a,e in (x**8-1).roots()]
 assert len(R)==9
 assert [(a,b,c) for a,b,c in product(R,repeat=3) if next((x for x in (a,b,c) if x!=0),0)==1 and 2*a-b+3*c==0]==[(1,K(-1),K(-1))]
 for a in [K.zero()]+[b for b,e in (x**8-1).roots()]:
  Y={7:0,8:0,9:0,10:0,12:-1,14:a,15:-1,17:1}
  assert (10+sum(c*prod(Y[k] for k in m) for m,c in D.items() if len(m)==2))+K.zero()!=0
if __name__=='__main__':run()
