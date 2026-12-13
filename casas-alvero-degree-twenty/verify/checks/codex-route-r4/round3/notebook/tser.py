from series import series
def lift(Y,d,A):
 new=sorted({i for m,c in D.items() if len(m)<=d+1 and c%19 for i in m if i not in Y})
 for t in product(R,repeat=len(new)):
  Z={**Y,**dict(zip(new,t))}
  if not test(Z,V):continue
  for tag,sol in series(J,Z,P,d,D):
   print('extra',idx,d,{i:str(v)[:18] for i,v in Z.items()},tag,flush=True)
   if len(Z)==11-len(J):
    print('again',len(list(series(J,Z,P,d+1,D))),flush=True)
