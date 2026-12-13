from jets import *
def branch(i,j=8):
 h,e,V,f=jet(i,j)
 r=min(Js[i]);u=f'x{r-1}'
 return h,e,V,f,r,u
for i in [0,1,5,6,7,8,13,14,4,9,10,3,11,12]:
 h,e,V,f,r,u=branch(i)
 print(i,Js[i],flush=True)
 # simple?
 lo=e[:-len(V)-1]
 def test(extra,addnew=[],show=True):
  head=h.replace(','.join('x'+str(k) for k in V)+',','')
  for k in addnew:
   head=head.replace(',a)',f',x{k},a)')
   extra=extra+[f'x{k}*subst(H,z,x{k})']
  try:print(singular(head+gb(lo+extra,show)+'if(vdim(I)>0 && vdim(I)<30){option(redSB);I=std(I);I;}',20).split('I[')[0] if False else singular(head+'option(redSB);'+gb(lo+extra,show),20),flush=True)
  except subprocess.TimeoutExpired:print('timeout')
 test([f'subst(diff(z*H,z),z,{u})'])
 P=f(2)
 for k in V:P=P.replace(f'x{k}',u)
 print('quadratic',P)
 test([P],[k for k in range(r,19) if f'x{k}' in P])
