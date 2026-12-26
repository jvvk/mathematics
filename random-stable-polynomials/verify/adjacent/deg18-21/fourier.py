from exact import F, isqrt
from functools import cache
import subprocess
D=10**18

@cache
def weights(n,h,even,freq):
    M=32768
    power=n+2*h
    J=(n-1)//2 if even else n//2
    sums=[[0]*(2*h+1) for _ in range(J)]
    for i in range(-M,M+1):
        mult=1 if abs(i)==M else 4 if i%2 else 2
        R=10*M*M
        g=R+10*i*i+(M*i if even else 0)
        base=isqrt((D*(M+i if even else M))**2*R**power//(M*M*g**power))
        u,v=1,0
        A,B=5*M,4*i
        for _ in range(2*freq):u,v=A*u-B*v,B*u+A*v
        den=(A*A+B*B)**freq
        for row in sums:
            term=base
            for k in range(2*h+1):
                row[k]+=mult*(term*(v if k%2 and not even else u)//den)
                term=term*i//M
            base=base*(M*M-i*i)//(M*M)
    error=100+(D*2*24*32**4*128)//(180*M**4)
    result={}
    for l,row in enumerate(sums):
        j=2*l+(2 if even else 1)
        for k,z in enumerate(row):
            y=z//(3*M)
            result[j,k]=(0,0) if not even and k%2 and freq==0 else (y-error,y+error)
    return result

def moment(n,h,freq):
    w=weights(n,h,False,freq)|weights(n,h,True,0)
    data=f'{n} {h}\n'+''.join(f'{x} {y}\n' for _,(x,y) in sorted(w.items()))
    return tuple(map(int,subprocess.check_output(['build/contract'],input=data,text=True).split()))

if __name__=='__main__':
    for n in range(18,22):
        for freq in range(5):
            for h in range(4):
                print(n,freq,h,*moment(n,h,freq),flush=True)
