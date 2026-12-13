from math import comb as C,prod
from itertools import product,combinations
from collections import Counter
from ast import literal_eval
import subprocess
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
def Epoly(p,I,upper):
 b={i:{(): (-1)**(20-i)} for i in range(p,21)}
 E=Counter()
 for k in range(p-1,7,-1):
  a=Counter()
  for j in range(k+1,21):
   for m,c in b[j].items():
    for d in range(j-k+1) if k in upper else [0] if k in I else [j-k]:
     if d+len(m)<=6:a[(k,)*d+m]-=C(20-k,j-k)*C(j-k,d)*c
  b[k]=a
  for m,c in a.items():E[m]+=C(20,k)//p*c
 E[()]+=sum(C(20,i)*(-1)**(20-i) for i in range(p,21))//p
 return E
def collect(E,links={},zeros=[]):
 D=Counter()
 for m,c in E.items():
  if not set(m).intersection(zeros):D[tuple(sorted(links.get(i,i) for i in m))]+=c
 return D
