#include <cstdio>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <algorithm>
using namespace std;
using I=long long;
constexpr int D=64;
int d,e,a[D],t[D],u[D],bound[D],first,last;
I nodes[D],hits,raw,roots;
I P[]={0,2684696,1524268,1088957,833581,654385,518780,412890,329133};
I Q[]={0,1709625,618120,281208,137079,68527,34595,17534,8901};
I ceildiv(I x,I y){return x/y+(x%y>0);}
I floordiv(I x,I y){return x/y-(x%y<0);}
struct Toeplitz{
 I r[10],lo,hi;
 double b[10][10],w[10],y[10];
 void init(){w[0]=r[0]=d*1000000+2000;}
 void next(int n){
   double c=0;int g[10];
   for(int i=1;i<n;i++){
    c+=b[n-1][i]*r[n-i];g[i]=(int)round(clamp(b[n-1][i]*256.,-10000.,10000.));
   }
   y[n]=c;
   I v=r[0]*65536,mid=0;
   for(int i=1;i<n;i++){
    v-=512*g[i]*r[i];mid+=512*g[i]*r[n-i];
    for(int j=1;j<n;j++){
     I l=g[i]*g[j];v+=l*r[abs(i-j)];mid-=l*r[abs(n-i-j)];
    }
   }
   lo=max(-r[0],ceildiv(mid-v,65536));hi=min(r[0],floordiv(mid+v,65536));
 }
 void put(int n,I x){
   r[n]=x;double v=clamp((x-y[n])/w[n-1],-1.,1.);
   w[n]=max(1.,w[n-1]*(1-v*v));
   b[n][n]=v;
   for(int i=1;i<n;i++)b[n][i]=b[n-1][i]-v*b[n-1][n-i];
 }
} A,B;
int bin[20][20];
bool root(){
 int f=0,h=0;
 for(int i=0;i<=d;i++){f+=a[i];h+=i%2?-a[i]:a[i];}
 if(!f||!h)return false;
 // Taylor about 1, Horner interval for x-1 in [-1/9,0], outward rounding
 I lo=0,hi=0;
 for(int j=d;j>=0;j--){
  I b=0;for(int i=j;i<=d;i++)b+=bin[i][j]*a[i];
  I l=b*1000000-(max(0LL,hi)+8)/9;
  hi=b*1000000+(max(0LL,-lo)+8)/9;lo=l;
 }
 return lo<=0&&hi>=0;
}
void finish(int n){
 raw++;
 for(int i=n;i<=48;i++){
  I x=0,y=0;
  for(int j=1;j<i&&j<=d;j++){x-=I(a[j])*t[i-j];y-=I(e)*a[d-j]*u[i-j];}
  if(i<=d){x-=a[i]*i;y-=e*a[d-i]*i;}
  if(abs(x)>bound[i]||abs(y)>bound[i])return;
  t[i]=x;u[i]=y;
  if(i==n+1&&!root())return;
 }
 hits++;
 for(int i=0;i<=d;i++)printf("%d%c",a[i],i<d?' ':'\n');
}
void rec(int n){
 nodes[n]++;
 int s=0,f=0;
 for(int i=1;i<n;i++){s-=a[i]*t[n-i];f-=e*a[d-i]*u[n-i];}
 A.next(n); B.next(n); I al=A.lo,ah=A.hi,bl=B.lo,bh=B.hi;
 I p=P[n],q=Q[n],den=p*p-q*q;
 // t = (p A + q B)/den
 I l=max<I>(-bound[n],ceildiv(p*al+q*bl,den)),h=min<I>(bound[n],floordiv(p*ah+q*bh,den));
 for(int j=ceildiv(s-h,n);j<=floordiv(s-l,n);j++){
  if(n==1 && (j<first||j>last))continue;
  a[n]=j;t[n]=s-n*j;
  I mn=max<I>(-bound[n],max(ceildiv(bl+q*t[n],p),ceildiv(p*t[n]-ah,q)));
  I mx=min<I>(bound[n],min(floordiv(bh+q*t[n],p),floordiv(p*t[n]-al,q)));
  int k0=ceildiv(f-mx,n),k1=floordiv(f-mn,n);
  if(2*n==d){k0=max(k0,e*j);k1=min(k1,e*j);}
  for(int k=k0;k<=k1;k++){
   a[d-n]=e*k;u[n]=f-n*k;
   if(abs(j)>20000||abs(k)>20000)continue;
   if(2*n+1>=d)finish(n+1);
   else{
    A.put(n,p*t[n]-q*u[n]);B.put(n,p*u[n]-q*t[n]);rec(n+1);
   }
  }
 }
}
int main(int argc,char**argv){
 for(int i=0;i<20;i++){bin[i][0]=1;for(int j=1;j<=i;j++)bin[i][j]=bin[i-1][j]+bin[i-1][j-1];}
 first=argc>2?atoi(argv[2]):-100;last=argc>3?atoi(argv[3]):100;
 d=atoi(argv[1]);assert(d>=2&&d<=14);
 // upper bound rounded up for powers
 I v=d*1000000;
 for(int i=1;i<=48;i++){v=(500*v+398)/399;bound[i]=v/1000000;}
 for(e=-1;e<=1;e+=2){
  a[0]=1;a[d]=e;A.init();B.init();rec(1);
 }
 fprintf(stderr,"d=%d raw=%lld hits=%lld\n",d,raw,hits);
}
