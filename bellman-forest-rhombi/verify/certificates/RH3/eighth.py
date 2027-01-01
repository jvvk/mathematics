"""Additional projections for the branch with two full gaps."""
import finite as b
from finite import arb,D,N,combinations_with_replacement,Path,product
import sys
def center(a):
    return arb('30.13966')-arb('.14')*(a-arb('6.6'))
def target(z):
    u=z+arb('1.4')
    return arb('.8966859')+u*(arb('.002588622')+u*(arb('-.000218518')+arb('.000015095')*u))
def angles(a,t,k):
    c=center(a)
    p=c-a+arb('.55')
    q=c+arb('.6')
    if k=='F':
        v=p
        r=[c-a-1,q]
    if k=='L':
        v=c-a-1+arb('1.55')*t
        r=[v-a,v,q]
    if k=='T':
        v=p+(c-arb('.55')-p)*t
        r=[v-a,v,v+a]
    if k=='N':
        v=c-arb('.55')+arb('.551')*t
        r=[v-a,v,v+a]
    if k in 'DW':
        v=c+arb('.001')+arb('.599')*t
        h=c+arb('.25')*(v-c)
        # W and D will instead use exact center in analytic tests; finite tests use affine offset
        r=[h-2*a,v-a,v,v+a] if k=='D' else [h-a,v,v+a]
    if k in 'GH':
        v=c-arb('.55')+arb('1.15')*t
        r=[v-a-(arb('1.58') if k=='G' else 0),v,v+a]
    return [x*D for x in r+[90-a/2]],v
if __name__=='__main__':
    b.angles=angles
    b.target=target
    b.lo,b.hi=arb('6.1'),arb('6.2')
    b.upper=True
    b.rad=arb(0)
    for pair in list(combinations_with_replacement('FLTNDW',2))+[('G','H')]:
        if pair[0] not in 'FLTG':continue
        b.key=''.join(pair)
        name=b.key+'8'
        if len(sys.argv)>1+int(b.gen) and name not in sys.argv:continue
        file=Path('weights')/(name+'.txt')
        if b.gen:b.out=file.open('w')
        else:
            b.weights={}
            for row in file.read_text().splitlines():
                i,j,k,*f=map(int,row.split())
                b.weights[i,j,k]=f
        b.counts=[0]*2
        b.corner.cache_clear()
        b.certify([(0,N)]*3)
        if b.gen:b.out.close()
        print(name,*b.counts,b.corner.cache_info().currsize,flush=True)
