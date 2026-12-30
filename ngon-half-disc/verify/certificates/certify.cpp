// c++ -O3 -std=c++17 -ffp-contract=off certify.cpp -o certify
// ./certify n bisection_depth
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <cstdio>
#include <limits>
#include <cfenv>
using namespace std;
constexpr int N=32;
constexpr double pi=3.141592653589793, pad=1.e-9, volpad=1.e-10;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
int n;
long long nodes=0,leaves=0;
struct Point {
    double x[N],grad[N],f;
    void eval(){
        f=-pi;
        for(int i=0;i<n;i++){
            // x in units of pi, 0 to 2.  Extend sin by its tangent at pi.
            double t=x[i];
            if(t>=1){
                f+=pi*(1-t);
                grad[i]=-pi;
                continue;
            }
            double z=pi*(t>.5?1-t:t), u=z*z;
            double c=1,s=1;
            for(int j=20;j>=2;j-=2){
                c=1-u*c/(j*(j-1));
                s=1-u*s/(j*(j+1));
            }
            f+=z*s;
            grad[i]=(t>.5?-pi:pi)*c;
        }
    }
    double tangent(const Point& y) const {
        double a=f;
        for(int i=0;i<n;i++) a+=grad[i]*(y.x[i]-x[i]);
        return a;
    }
};
double vol(double *a){
    sort(a,a+n);
    int k=0;
    double d[N];
    for(int i=0;i<n;i++){
        d[i]=a[i]>0;
        if(a[i]<=0) k++;
    }
    // Process crossing intervals by decreasing left, increasing right endpoint.
    for(int i=k-1;i>=0;i--){
        double left=0;
        for(int j=k;j<n;j++){
            left=(a[j]*d[j]-a[i]*left)/(a[j]-a[i]);
            d[j]=left;
        }
    }
    return d[n-1];
}
struct Ans {double lo,hi;};
Point *v[N];
double dist2[N][N];
void update(int i){
    for(int j=0;j<n;j++)if(j!=i){
        double d=0;
        for(int h=0;h<n;h++){
            double a=v[i]->x[h], b=v[j]->x[h];
            d+=(a-b)*(a-b)*min(1.,pi*max(a,b));
        }
        dist2[i][j]=dist2[j][i]=d;
    }
}
Ans run(int depth){
    ++nodes;
    double mn=v[0]->f,mx=mn;
    int top=0;
    for(int i=1;i<n;i++){
        mn=min(mn,v[i]->f);
        if(mx<v[i]->f){mx=v[i]->f;top=i;}
    }
    if(mn>pad) return {1,1};
    if(mx < -pad){
        int i=0;
        for(;i<n && v[top]->tangent(*v[i]) < -pad;i++){}
        if(i==n)return {0,0};
    }
    if(depth==0){
        leaves++;
        Point mid;
        for(int i=0;i<n;i++){
            double z=0;
            for(int j=0;j<n;j++) z+=v[j]->x[i];
            mid.x[i]=z/n;
        }
        mid.eval();
        double l[N],h[N];
        for(int i=0;i<n;i++){
            l[i]=v[i]->f-pad;
            h[i]=mid.tangent(*v[i])+pad;
        }
        return {vol(l),vol(h)};
    }
    int a=0,b=1;
    double best=-1;
    for(int i=0;i<n;i++) for(int j=0;j<i;j++){
        if(dist2[i][j]>best){best=dist2[i][j];a=i;b=j;}
    }
    Point mid;
    for(int j=0;j<n;j++) mid.x[j]=(v[a]->x[j]+v[b]->x[j])*.5;
    mid.eval();
    auto child=[&](int i){
        Point* orig=v[i];
        double save[N];
        for(int j=0;j<n;j++) save[j]=dist2[i][j];
        v[i]=&mid;
        update(i);
        Ans r=run(depth-1);
        v[i]=orig;
        for(int j=0;j<n;j++) dist2[i][j]=dist2[j][i]=save[j];
        return r;
    };
    Ans l=child(a),r=child(b);
    return {(l.lo+r.lo)*.5,(l.hi+r.hi)*.5};
}
int main(int argc, char**argv){
    assert(argc==3 && fegetround()==FE_TONEAREST);
    n=atoi(argv[1]);
    int depth=atoi(argv[2]);
    assert(n>=4 && n<=N && depth>=0 && depth<=80);
    Point p[N];
    for(int i=0;i<n;i++){
        v[i]=p+i;
        for(int j=0;j<n;j++) p[i].x[j]=j<=i?2./(i+1):0;
        p[i].eval();
    }
    for(int i=0;i<n;i++)update(i);
    Ans ans=run(depth);
    constexpr double scale=1.e12;
    printf("%2d %2d  %.12f  %.12f  %lld %lld\n",n,depth,floor((ans.lo-volpad)*scale)/scale,ceil((ans.hi+volpad)*scale)/scale,nodes,leaves);
}
