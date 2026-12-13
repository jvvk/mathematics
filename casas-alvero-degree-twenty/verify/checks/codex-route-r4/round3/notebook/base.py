from math import comb as C,prod
from itertools import product,combinations
from collections import Counter
from ast import literal_eval
import subprocess
Js=[literal_eval(l) for l in open('rerun8.out') if l.startswith('(')]
def singular(src,limit=40):
 s=subprocess.run(['Singular','-q','--no-rc','--no-warn','--no-shell','--no-tty'],input=src+'\nquit;\n',capture_output=True,text=True,timeout=limit)
 if s.returncode or '?' in s.stdout or s.stderr:
  print(src[-2000:],s.stdout[-1000:],s.stderr)
  raise ValueError()
 return s.stdout.strip()
def add(a):return '('+'+'.join(list(a) or ['0'])+')'
def scaled(p,r,j=8,m=8):
 n=p-m
 y={k:'0' if k<j else ('1' if k==j else 'x'+str(k)) for k in range(m,r)}
 b={r:'1'}
 for k in reversed(range(m,r)):
  b[k]=add(f'{-C(20-k,i-k)%p}*{b[i]}*{y[k]}^{i-k}' for i in range(k+1,r+1))
 h=add(f'{C(20,i)//p%p}*{b[i]}*z^{i-m}' for i in b)
 head=f'ring R={p},(z,'+','.join(y[k] for k in range(j+1,r))+',a),dp;\n'
 head=head.replace(',,',',')
 head+=f'poly h={h};poly D=subst(h,z,1);poly H=h-D*z^{n};\n'
 eq=['z']
 if j>m:eq.append('subst(diff(H,z),z,0)')
 for k in range(j+1,r):
  eq.append(f'{y[k]}*subst(H,z,{y[k]})')
 return head,eq
def gb(eq,show=False):
 return 'ideal I=std(ideal('+','.join(eq or ['0'])+'));vdim(I);'+('if(vdim(I)>0 && vdim(I)<30){I;}' if show else '')+'\n'
if __name__=='__main__':
 for p,r in [(19,10),(19,11),(19,12),(17,12),(17,10)]:
  for j in range(8,r):
   head,eq=scaled(p,r,j)
   print(p,r,j,singular(head+gb(eq+['D','a'],True)+gb(eq+['a'],True)+gb(eq+['subst(H,z,0)','a'],True)),flush=True)
