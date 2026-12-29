// clang++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off certify.cpp -o certify
#include <algorithm>
#include <bit>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
using namespace std;

static_assert(numeric_limits<double>::is_iec559 && sizeof(double)==8);
double up(double x) {
    assert(fabs(x)<0x1p900);
    if (x==0) return numeric_limits<double>::denorm_min();
    uint64_t b=bit_cast<uint64_t>(x);
    return bit_cast<double>(x>0 ? b+1 : b-1);
}
double dn(double x){return -up(-x);}
struct I {
    double l,h;
    I(double a=0):l(a),h(a){}
    I(double a,double b):l(a),h(b){}
};
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
I operator-(I a,I b){return {dn(a.l-b.h),up(a.h-b.l)};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,I b){
    double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;
    return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};
}
I operator/(I a,I b){
    assert(b.l>0);
    return a*I(dn(1/b.h),up(1/b.l));
}
I smaller(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
constexpr double pi0=0x1.921fb54442d18p1;
const I pi(dn(pi0),up(pi0));
I exponential(I x){
    assert(x.l>=-40 && x.h<=40);
    I t=x/64, z=1;
    for(int k=20;k>=1;--k) z=1+z*t/k;
    z=z+I(-1e-19,1e-19);
    for(int k=0;k<6;++k) z=z*z;
    return z;
}
I sc[13],cc[13],ac[26];
void coefficients(){
    sc[0]=cc[0]=1;
    for(int k=1;k<=12;++k){
        sc[k]=-sc[k-1]/((2*k)*(2*k+1));
        cc[k]=-cc[k-1]/((2*k)*(2*k-1));
    }
    for(int k=0;k<=25;++k) ac[k]=I(k%2?-1:1)/(2*k+1);
}
I trig(I x, const I *c){
    assert(x.l>0 && x.h<1.6);
    I xx=x*x,z=c[12];
    for(int k=11;k>=0;--k) z=c[k]+xx*z;
    return z+I(-1e-20,1e-20);
}
I sine(I a,I complement){
    I x=pi*smaller(a,complement);
    I s=x*trig(x,sc);
    assert(s.l>0 && s.h<2);
    return s;
}
I atansmall(I t){
    assert(t.l>=-0.51 && t.h<=0.51);
    I tt=t*t,z=ac[25];
    for(int k=24;k>=0;--k) z=ac[k]+tt*z;
    return t*z+I(-1e-16,1e-16);
}
// atan(x) for real x. Symmetry, reciprocal, tangent subtraction.
I arctan(I x){
    if(x.h<0) return -arctan(-x);
    if(x.h>1.1) return pi/2-arctan(I(1)/x);
    if(x.h>0.5) {
        assert(x.l>0);
        return pi/4+atansmall((x-1)/(x+1));
    }
    return atansmall(x);
}
I angle(I D,I C,I sr,I cr){
    // q here is a guess only. The residual gives an enclosure.
    double c=C.h,d=D.h;
    double q=min(1/sqrt(d),1/cbrt(c*d*d));
    for(int k=0;k<5;++k)
        q*=((3*q+2*c)+1/(q*q*q*d*d))/(4*q+3*c);
    assert(q>0 && isfinite(q));
    I F=I(q)*q*q*(q+C)*D*D;
    assert(F.l>0.99999 && F.h<1.00001);
    I Q=I(q)/I(min(1.,F.l),max(1.,F.h));
    // arg(1 - Q exp(-i pi r)) / pi
    I e=0.5-arctan((1-Q*cr)/(Q*sr))/pi;
    assert(e.l>-0.01 && e.h<1.01);
    return e;
}
struct Node {I x,b,w;};
Node node(int i,double step,int power){
    I a=exponential(I(i)*step);
    I x=a/(1+a),b=I(1)/(1+a);
    I w=step*x*b;
    for(int k=1;k<power;++k) w=w*x;
    return {x,b,w};
}
I err(I M,double width,double step){
    assert(width>0 && step>0);
    return 2*M/(exponential(2*pi*width/step)-1);
}
I tail(double step,int count,int k){
    assert(count>=0 && count<1000000);
    return exponential(-I(step)*count*k)/k;
}
int main(int argc,char**argv){
    assert(fegetround()==FE_TONEAREST && up(0)>0 && up(1)>1 && dn(-1)<-1);
    coefficients();
    int L=argc>1 ? atoi(argv[1]):22;
    assert(L>=12 && L<=28);
    double dr=3./(L+5);
    int nr=ceil(L/3.8/dr),pr=ceil((L+1)/2./dr);
    I outer=err(20,.5,dr)+12*(tail(dr,nr,3)+tail(dr,pr,2));
    I sum=0,inner=0;
    long long calls=0;
    for(int i=-nr;i<=pr;++i){
        auto [r,b,w]=node(i,dr,3);
        I sr=sine(r,b);
        I cr=r.h<=0.5 ? trig(pi*r,cc) : -trig(pi*b,cc);
        double B=max(0.,L+3.8*log(r.l));
        double hv=min(.5,r.l),hy=min(1.25,dn(3.75*r.l));
        double dv=6*hv/(B+5),dy=6*hy/(B+5);
        int nv=ceil(B/(2*dv)),pv=ceil(B/dv),ny=ceil(B/dy);
        I H=3+I(max(-i,0))*dr;
        I ev=err(H,hv,dv)+b*(tail(dv,nv,2)+tail(dv,pv,1));
        I ey=err(2*H,hy,dy)+2*b*tail(dy,ny,1);
        vector<Node> ys;
        for(int j=-ny;j<=ny;++j) ys.push_back(node(j,dy,1));
        I block=0,mass=0;
        for(int j=-nv;j<=pv;++j){
            auto [v,f,wv]=node(j,dv,2);
            I u=r*v,d=r*f;
            I su=sine(u,b+d),sd=sine(d,b+u);
            I C=su/sd,fac=su/sr;
            I row=0;
            for(auto [y,g,wy]:ys){
                I a=u*y,c=u*g;
                I D=fac*sine(a,b+d+c)/sine(a+d,b+c);
                row=row+wy*angle(D,C,sr,cr);
            }
            calls+=ys.size();
            mass=mass+wv;
            block=block+wv*row;
        }
        sum=sum+24*w*block;
        inner=inner+24*w*(ev+mass*ey);
    }
    I delta=outer+inner,result=sum+I(-delta.h,delta.h);
    printf("L=%d  nodes=%lld  r=[-%d,%d]\n",L,calls,nr,pr);
    printf("finite sum  [%.17g, %.17g]\n",sum.l,sum.h);
    printf("error upper bounds  outer %.17g  inner %.17g\n",outer.h,inner.h);
    printf("p  [%.17g, %.17g]  [%a, %a]\n",result.l,result.h,result.l,result.h);
    assert(result.l>0 && result.h<1);
}
