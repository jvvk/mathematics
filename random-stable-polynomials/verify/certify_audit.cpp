// certify.cpp with counters added (lines marked AUDIT); prints the same enclosures on stdout and, on stderr,
// the number of summed terms, the largest box count, prefix value and weight for each degree and side.
// maxpref is cumulative over the run, so its last value is the overall maximum. These maxima are the bounds
// used in the rounding argument of Proposition 6.3. Output: certify_audit.log.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;

using I=int64_t;
const I S=I(1)<<46;
const double eps=1.e-10;
int n,B,m,l,b[4],stride[4];
double h;
vector<I> pref;
bool upper;
double total;
long long nterms=0; I maxcount=0, maxpref=0, maxw=0;

// Integrate a single sign over a grid box, omitting its normalizer.
I weight(bool plus,int d){
    bool distinct=true;
    for(int i=1;i<d;i++)if(b[i]==b[i-1])distinct=false;
    double v=1;
    for(int i=0;i<d;i++){
        v*=h;
        for(int j=0;j<i;j++)v*=h*(b[i]-b[j]+(distinct?0:1));
    }
    if(v==0)return 0;
    double lo[9],hi[9];
    for(int mask=0;mask<(1<<d);mask++){
        double a[9]={1};
        int r=0;
        if(!plus){a[0]=-1;a[1]=1;r=1;}
        if(n-2*d>r){a[r+1]=1;if(r)a[1]=0; r++;}
        for(int i=0;i<d;i++){
            double y=h*(b[i]+((mask>>i)&1))-2;
            for(int j=r+2;j>=2;j--)a[j]+=a[j-2]+y*a[j-1];
            a[1]+=y*a[0];r+=2;
        }
        for(int j=0;j<=n;j++){
            if(!mask)lo[j]=hi[j]=a[j];
            else{lo[j]=min(lo[j],a[j]);hi[j]=max(hi[j],a[j]);}
        }
    }
    double s=0;
    for(int j=0;j<=n;j++){
        double a=upper?max(0.,max(lo[j],-hi[j])):max(hi[j],-lo[j]);
        s+=a*a;
    }
    for(int i=0;i<(d+1)/2;i++)v/=s;
    if(d%2==0)v/=sqrt(s);
    return I(S*v*(upper?1+eps:1-eps))+(upper?1:0);
}
void visit(bool plus,int i,int idx){
    int d=plus?m:l;
    if(i<d){
        for(int j=i?b[i-1]+(upper?0:1):0;j<B;j++){
            b[i]=j;visit(plus,i+1,idx+(plus?0:j*stride[i]));
        }
        return;
    }
    if(!plus){pref[idx]=weight(false,l);return;}
    int a[4],c[4];
    for(int j=0;j<l;j++){
        a[j]=b[j]+(upper?0:1);
        c[j]=j+1<m?b[j+1]-(upper?0:1):B-1;
        if(a[j]>c[j])return;
    }
    I count=0;
    for(int mask=0;mask<(1<<l);mask++){
        int sign=1,p=0;
        for(int j=0;j<l;j++){
            if(mask>>j&1){sign=-sign;p+=(a[j]-1)*stride[j];if(!a[j]){sign=0;break;}}
            else p+=c[j]*stride[j];
        }
        if(sign)count+=sign*pref[p];
    }
    if(count){I w=weight(true,m); nterms++; if(llabs(count)>maxcount)maxcount=llabs(count); if(w>maxw)maxw=w; total+=double(count)*w;}
}
double factor(int d,bool plus){
    // Gamma((d+1)/2)/pi^((d+1)/2) times the basis volume
    double p=upper?3.14159:3.14160;
    double f=(d%2==0?1:1/p);
    for(int i=d-1;i>=1;i-=2)f*=i/(2*p);
    for(int i=0;i<d+1-(plus&&n%2==0);i++)f*=sqrt(2.);
    return f;
}
int main(){
    for(n=2;n<=8;n++){
        m=n/2;l=(n-1)/2;
        B=n<=5?128:256;h=4./B;
        int size=1;
        for(int i=0;i<l;i++){stride[i]=size;size*=B;}
        printf("%d",n);
        for(int t=0;t<2;t++){
            upper=t;pref.assign(size,0);visit(false,0,0);
            for(int i=0;i<l;i++)for(int j=stride[i];j<size;j++)
                if((j/stride[i])%B)pref[j]+=pref[j-stride[i]];
            for(I v:pref) if(v>maxpref)maxpref=v;
            total=0;nterms=0;maxcount=0;maxw=0;visit(true,0,0);
            fprintf(stderr,"n=%d upper=%d terms=%lld maxcount=%lld maxpref=%lld maxw=%lld log2(maxcount*maxw)=%.2f\n",n,(int)upper,nterms,(long long)maxcount,(long long)maxpref,(long long)maxw,log2((double)maxcount*(double)maxw+1));
            double ans=total/S/S*factor(m,true)*factor(l,false)/2;
            printf(" %.9f",ans*(upper?1.00001:.99999));fflush(stdout);
        }
        puts("");fflush(stdout);
    }
}
