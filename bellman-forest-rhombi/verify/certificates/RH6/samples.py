"""Sample the real-root formula with certified global root exclusions."""
from witness import *
angles='4.824 4.823 4.822 4.8 4.797 4.796 4.79 4.7 4.5 4.4 4.2 4 3.8 3.7 3.6 3.5 3.2 3 2.8 2.6 2.5 2.3 2.1 2 1.9 1.5 1 .8 .5 .1 .01 .001 .0001'.split()+['1e-'+str(i) for i in range(5,16)]
def display(A):
    p,v,bs,xx,ev=calc(A)
    E=v*sin(p.a)
    u=arb('1e-17')
    assert abs(v-arb(simple(v)))<u and abs(E-arb(simple(E)))<u
    assert abs(E-arb(simple(E)))<u*E
    assert all(rad(x)<1e-20 for x in xx)
    # recertify uniqueness on a simple box centered on the printed root
    digits=16 if ctx.prec==126 else ctx.prec//9
    pts=[x.mid().str(digits+3,radius=False) for x in xx]
    halo=[arb(x,arb('1e-'+str(digits))) for x in pts]
    assert all(x.contains_interior(r) for x,r in zip(halo,xx))
    assert newton(p,bs,halo,1)[1]
    print(A,simple(v),simple(E),*(b.label() for b in bs),
          'boxes',ev.cnt['boxes'],'roots',len(ev.roots),flush=True)
    print('   coordinates',' '.join(pts)+(' radius 1e-'+str(digits) if digits!=16 else ''),flush=True)
    if max(b.count() for b in bs)<=1000:
        steps=path(p,bs,xx)
        print('   straight',sum(arc is None for pt,arc in steps)-1,'arcs',sum(arc is not None for pt,arc in steps))
if __name__=='__main__':
    for A in (sys.argv[1:] or angles):display(A)
