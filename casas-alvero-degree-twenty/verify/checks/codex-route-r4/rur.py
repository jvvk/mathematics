from probe import *
def basis(p,r,start,seq):
 h,e=scaled(p,r,7,7)
 h=h.replace('poly H=h-D','poly H=h-a')
 eq=['z','a-D']
 for i in range(8,r):
  if seq[i-8]!=i:eq.append('x%d-'%i+('x%d'%seq[i-8] if seq[i-8]>1 else str(seq[i-8])))
 h+='poly B=H;'
 for i in [1]+sorted(set(seq)-{0,1}):
  s='1' if i==1 else 'x%d'%i
  h+=f'poly T{i}=subst(B,z,{s});poly W{i}=B-T{i};B=W{i} div (z-{s});if(W{i}!=B*(z-{s})){{ERROR("division");}}'
  if i!=1:eq.append(f'T{i}')
 return h+'option(redSB);'+gb(eq)
if __name__=='__main__':
 for seq in [[8,9,10],[0,9,10],[8,8,10]]:
  s=basis(19,11,7,seq)
  print(seq,singular(s))
  try:
   print(singular(s+'ring S=19,(z,a,x10,x9,x8),lp;ideal B=fglm(R,I);size(B);deg(B[size(B)]);',70))
  except Exception as ex:print(str(ex))
