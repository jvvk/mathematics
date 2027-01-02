"""Integer verification of the finite model computation described in Section 13 of the paper (exploratory limit, not part of the proof)."""
if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from fractions import Fraction as F
Q=10**12
A=10**8
def read_deficits():
    data=[list(map(int,line.split())) for line in open('deficit.out')]
    assert [i for i,d in data]==list(range(30001))
    assert all(0<=d<=Q for _,d in data)
    return [d for i,d in data]
D=read_deficits()
blocks=[]
records=0
with open('patterns.txt') as stream:
    for head in stream:
        k,n,count=map(int,head.split())
        assert k>=1 and n>=4*k and count>0
        load=[0]*n
        mass=0
        for j in range(count):
            *row,z=map(int,next(stream).split())
            assert z>0
            mass+=z
            if len(row)==1:
                r=row[0]
                assert r>=2*k and 2*r+1<n
                load[r]+=4*z
                load[n-1-r]+=4*z
            else:
                assert len(row)==3 and min(row)>=k and 2*sum(row)+3==n
                for r in row:
                    load[2*r]+=z
                    load[2*r+1]+=z
        assert all((j+1)*u<=4*A for j,u in enumerate(load))
        blocks.append((F(n,2*k),mass))
        records+=count
        print('size',blocks[-1][0],'rows',count,'mass/1e8',mass)
f=0
slack=Q
for i in range(6501):
    f=max(f,Q-D[i]) if i<6500 else Q
    if i<4200: assert f==0
    if i<=5000: assert f<=6*Q//10
    if i<=6000: assert f<=9*Q//10
    if f:
        m=max(z for v,z in blocks if v<=F(i,1000))
        slack=min(slack,m*(Q//A)-f)
assert slack>=0 and F(18,11)*F(22,13)>F('2.71829')
print('blocks',len(blocks),'rows',records,'minimum slack/1e12',slack)
