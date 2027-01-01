"""Feasible polygons throughout the remaining open interval. Only an upper bound."""
from verify import D,arb,jet
def roof(a,x):
    b=90*D-a/2
    q=(1/(2*x.cos())-b.cos())/b.sin()
    return b-2*q.atan()
def equation(a,x):
    b=90*D-a/2
    return 2*b.sin()*x.sin()-(b-roof(a,x)).cos()
def seat(a):
    x=17*D
    box=16*D+arb(0,4*D)
    assert equation(a,16*D)<0 and equation(a,19*D)>0 and equation(a,jet(box))[1]>0
    for i in range(6):
        box=x-equation(a,x)/equation(a,jet(box))[1]
        x=box.mid()
    return box
def length(a):
    x=seat(a)
    y=roof(a,x)
    n=int(float((y-x)/a+1)/2)
    assert n>=2 and (2*n-1)*a<=y-x<(2*n+1)*a
    g=(y-x-n*a)/(n-1)
    b=90*D-a/2
    X=1/(2*x.cos())
    Y=(1-X*b.cos())/b.sin()
    def dist(t,r,s):
        return ((t.cos()/(g/2).cos()-r)**2+(t.sin()/(g/2).cos()-s)**2).sqrt()
    M=2*(dist(x+a+g/2,2*X,0)+(n-2)*2*((g+a)/2).sin()/(g/2).cos()+dist(y-a-g/2,X,Y))
    return n,g/D,M
if __name__=='__main__':
    for i in range(590):
        a=D*arb(2*i+1,1)/200
        x=seat(a)
        y=roof(a,x)
        dx=-equation(jet(a),x)[1]/equation(a,jet(x))[1]
        assert roof(jet(a),jet(x,dx))[1]<dx
        assert x>a and y+a<90*D-a/2 and y<40*D
    a=D*arb('5.9')
    x=seat(a)
    assert 3*a<roof(a,x)-x<5*a
    print('590 intervals checked')
    for s in ['.01','.1','1','2','3','4','5','5.5','5.8','5.9']:
        n,g,m=length(D*arb(s))
        print(s,n,g.str(14),m.str(16))
