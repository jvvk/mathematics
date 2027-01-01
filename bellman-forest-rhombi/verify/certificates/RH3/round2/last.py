import boxes as b
from boxes import arb,D,N,combinations_with_replacement,Path
def angles(a,t,k):
    Q=arb('25.85')
    q=Q+a
    if k=='A':
        v=Q+(arb('18.95')+a-Q)*t
        r=[arb('19.5'),arb('20.6'),v,v+a]
    if k=='B':
        v=Q+a*t
        r=[v-a,v,q,v+a]
    if k=='C':
        z=arb('20.58')+arb('5.27')*t
        v=z+a
        r=[z,v,v+a]
    if k=='E':
        z=arb('18.95')+arb('1.63')*t
        v=z+a
        r=[z,z+arb('.8'),z+arb('1.6'),v,v+a]
    if k=='F':
        v=Q
        r=[Q,q]
    return [x*D for x in r+[90-a/2]],v
b.angles=angles
b.more=True
b.last=True
b.upper=False
b.lo,b.hi=arb('8.05'),arb('8.1')
import sys
for pair in combinations_with_replacement('ABCEF',2):
    b.key=''.join(pair)
    name=b.key+'3'
    if len(sys.argv)>1+int(b.gen) and name not in sys.argv:continue
    file=Path('certs')/(name+'.txt')
    if b.gen:b.out=file.open('w')
    else:
        b.weights={}
        for row in file.read_text().splitlines():
            i,j,k,*f=map(int,row.split())
            b.weights[i,j,k]=f
    b.counts=[0]*3
    b.corner.cache_clear()
    b.certify([(0,N)]*3)
    if b.gen:b.out.close()
    print(name,*b.counts,b.corner.cache_info().currsize,flush=True)
