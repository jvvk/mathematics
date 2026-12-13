from probe import *
def ex(J,y,p=101):
 n=max(y)
 if min(y)<0:return
 s=f'ring R={p},(z,'+','.join('x%d'%k for k in range(n+1))+'),dp;'
 def X(k):return 'x%d'%k if k>=0 else '0'
 s+='poly b20=1;poly b19=-x0;'
 ys=dict(zip([k for k in range(7,19) if k not in J],y))
 for k in range(18,6,-1):
  a=X(ys.get(k,0))
  s+=f'poly b{k}=-'+add(f'{C(20-k,j-k)%p}*b{j}*{a}^{j-k}' for j in range(k+1,21))+';'
 s+='poly B='+add(f'{C(20,k)%p}*b{k}*z^{k-7}' for k in range(7,21))+';'
 eq=['z']
 for k in range(n+1):
  s+=f'poly t{k}=subst(B,z,x{k});B=(B-t{k}) div (z-x{k});'
  eq.append(f't{k}')
 s+=gb(eq)
 print(J,y,singular(s,90))
if __name__=='__main__':
 ex(Js[12],[1,1,2,2,2,1,3])
 ex(Js[2],[1,2,3,3,3,4,4,2,4])
