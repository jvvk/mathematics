exec(open('explore.py').read().split('S=list')[0])
for l in open('rerun8.out'):
 if not l.startswith('('):continue
 J=literal_eval(l)
 if J not in [literal_eval(q) for q in open("rerun8.out") if q.startswith("(")][-3:]:continue
 print(J)
 for t in product(*[[1] if i in J else [0,1] for i in range(8,17)]):
  I=dict(zip(range(8,17),t))
  b={20:1,19:-1,18:1,17:-1}
  for i in range(16,7,-1):b[i]=-sum(C(20-i,j-i)*b[j]*I[i]**(j-i) for j in range(i+1,21))
  if sum(C(20,i)*b[i] for i in b)%289:continue
  d=sum(C(20,i)*b[i]*i for i in b)//17%17
  L={}
  for k in I:
   if k in J:continue
   a=dict.fromkeys(b,0)
   for i in range(16,7,-1):
    a[i]=-sum(C(20-i,j-i)*(a[j]*I[i]**(j-i)+(k==i)*(j-i)*b[j]*I[i]**(j-i-1)) for j in range(i+1,21))
   L[k]=sum(C(20,i)*a[i] for i in a)//17%17
  print(''.join(map(str,t)),[i for i in sorted(b) if b[i]%17],d,{i:v for i,v in L.items() if v and I[i]==0},{i:v for i,v in L.items() if v and I[i]})
