from base import *
def mod(i,p=101,m=8):
 J=Js[i]
 K=[k for k in range(m,19) if k not in J]
 head=f'ring R={p},('+','.join('y'+str(k) for k in K)+',c),dp;\n'
 head+='poly b20=1;poly b19=-c;\n'
 for k in reversed(range(m,19)):
  x='c' if k in J else f'y{k}'
  head+=f'poly b{k}=-'+add(f'{C(20-k,j-k)%p}*b{j}*{x}^{j-k}' for j in range(k+1,21))+';\n'
 head+='poly E='+add(f'{C(20,k)%p}*b{k}*c^{k-m}' for k in range(m,21))+';\n'
 eq=[f'E div c^{min(K)-m}']
 for k in K:
  s=add(f'{C(20,j)%p}*b{j}*'+add(f'y{k}^{j-m-1-t}*c^{t}' for t in range(j-m)) for j in range(m+1,21))
  eq.append(s if k in [m,10,16] else f'y{k}*{s}')
 return head+'ideal I='+','.join(eq)+';option(redSB);ideal G=std(I);dim(G);vdim(G);\n'
if __name__=='__main__':
 for i in [17,15,16]:
  print(i,flush=True)
  try:print(singular(mod(i),50),flush=True)
  except subprocess.TimeoutExpired:print('timeout')
