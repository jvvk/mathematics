// clang++ -std=c++17 -O3 -ftrapv large.cpp -o large
#include <algorithm>
#include <cassert>
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
#include <cstdio>
#include <vector>
using namespace std;
using L=long long;
using I=__int128;
using V=vector<L>;
const L Q=1000000000000LL, R=1000000000, P=1000000000000000000LL, H=100000000000000LL;
L down(I x,I y){assert(x>=0 && y>0 && x/y<9000000000000000000LL);return x/y;}
L up(I x,I y){return down(x+y-1,y);}
L mul(L a,L b){return down(I(a)*b,Q);}
L hi(L a,L b){return up(I(a)*b,Q);}
L ceilratio(L a,L b){return up(I(a)*Q,b);}
L p[25],lg[25],wlo[25],whi[25];
// Grid for the distribution of the auxiliary sum in units of 1/B.
struct Law{
 int B,N;
 V C,M,U;
 Law(int B,L l,L h,int n=24):B(B),N(4*B),C(N+1),M(N+1),U(N+1){
    assert(B<=20000);
    int q=h==0?1:n<24?B:down(wlo[24]*B,h);
    assert(1<=q && q<=B);
    V low(N+1),high(N+1),a(B+1),b(B+1);
    low[0]=down(I(q)*q*P,B*B);
    high[0]=up(I(q)*q*P,B*B);
    for(L j=q+1;j<=B;j++){
        L d=2*j-1, t=H/d, sum=0;
        for(int k=1;k<=39;k+=2){sum+=t/k;t/=d*d;}
        a[j]=4*j*sum;
        b[j]=4*j*(sum+50);
    }
    for(int k=q+1;k<=N;k++){
        I x=0,y=0;
        for(int j=q+1;j<=min(k,B);j++){
            x+=I(a[j])*low[k-j];y+=I(b[j])*high[k-j];
        }
        low[k]=down(x,k*I(H)); high[k]=up(y,k*I(H));
    }
    if(h){
        for(int j=0;j<n;j++){
            int s=up(lg[j]*B,l);
            for(int k=N;k>=0;k--){
                low[k]=down(I(p[j]-2)*low[k]+(k>=s?2*I(low[k-s]):0),p[j]);
                high[k]=up(I(p[j]-2)*high[k]+(k>=s?2*I(high[k-s]):0),p[j]);
            }
        }
    }
    I tot=0,err=0,m=0,u=0;
    for(int k=0;k<=N;k++){
        tot+=low[k];err+=high[k]-low[k];m+=I(k)*low[k];u+=I(k)*k*low[k];
        C[k]=down(tot,P/Q);M[k]=down(m,(P/Q)*B);U[k]=up(u,(P/Q)*B*B);
    }
    for(int j=0;j<=N;j++)assert(high[j]>=low[j]);
    assert(err<=P/10000000 && tot<=P);
 }
 // h=0 reserves 20 units for the unrounded tail
 int idx(L s,L l,L h){
    L subtract=up(I(h?180:224)*R*Q,100*l);
    return down(I(s-subtract)*B,2*Q)-(h?0:20);
 }
};
// Opposite-error transforms on the s grid.
const int T=1000, N=30*T;
V cap(N+1,0),D(N+1),A(N+1);
void includeLaw(int B,L l,L h,int n=24){
 Law law(B,l,h,n);
 for(int i=3200;i<=6000;i++){
    int j=law.idx(i*(Q/T),l,h);
    assert(j>0 && j<=law.N && law.C[j]>=Q/10);
    cap[i]=max(cap[i],ceilratio(Q+Q/100000,law.C[j])-Q);
 }
}
void tables(){
 for(int n=2;n<24;n++)includeLaw(600,wlo[n],whi[n],n);
 for(L l=wlo[24];l<300*R;){
    L h=l*106/100;
    includeLaw(1100,l,h);
    l=h;
 }
 includeLaw(9000,300*R,0);
 for(int i=0;i<=N;i++) D[i]=i<=8*T?Q:up(D[i-1]*T,T+1);
 for(int pass=0;pass<30;pass++){
    I total=I(Q)*T*T/1000000;
    for(int i=N;i>=3200;i--){
        if(i<N)total+=I(2*i+1)*D[i-T];
        A[i]=100+up(total,i*i);
        if(i<=6000) A[i]=min(cap[i],A[i]);
    }
    total=I(Q)*T*T/1000000;
    for(int i=N;i>=4200;i--){
        if(i<N)total+=I(2*i+1)*A[i-T];
        D[i]=min(D[i],100+up(total,i*i));
    }
 }
 for(int i:{3200,4000,5000,5249,6000,6249,7249})printf("s*1000=%d U=%lld D=%lld\n",i,A[i],D[i]);
 assert(A[3200]<3*Q && A[5249]<Q/2);
 assert(A[6249]<8*Q/100); // E_+(6.249)<0.08, used in Section 10
}
L shape(L x){
 return mul(x,59*Q/100+9*x/100-up(16*I(x)*x,100*Q)+mul(mul(x,x),x)/20);
}
// Lower bound on exp(x), capped at 1e8.
L ex(L x){
 x=min(x,20*Q);
 L a=100000000,t=a;
 for(int k=1;k<=60;k++){
    t=down(I(t)*x,k*Q);
    a=min(10000000000000000LL,a+t);
 }
 return a/100000000;
}
L score(int B,L l,L h,bool full, Law& law){
 const L v=725*Q/100, v0=v-Q/5000, y=5200*Q/1000;
 L m=full?2*v+up(21*I(R)*Q,10*l):2*v+3*Q/100+up(211*I(R)*Q,100*l);
 L benefit=mul(5*Q-ceilratio(m,y),Q-D[v0/(Q/T)]);
 V ar(B+1),cost(law.N+1,-1);
 int start=max(up((full?155:80)*B,1000),up(54*R*B,10*l));
 for(int j=1;j<=B;j++)ar[j]=shape(j*Q/B);
 // Lower sum over labels of the one small hit.
 L single=0;
 for(int j=start;j<B;j++){
    L t=j*Q/B, t1=up((j+1)*Q,B);
    L z=min(I(20)*Q,I(t)*l/R);
    L c=z>=10*Q?997:970;
    L pmin=max(199LL,ex(z*c/1000));
    L rlo=Q-up(Q,pmin-1); // sqrt(1-2/p) >= 1-1/(p-1)
    L a=max(0LL,shape(mul(t,rlo))-up(Q,pmin-2)-10);
    L W=4*Q-ceilratio(m-c*t/1000,y);
    L f=Q-D[(v0-t1)/(Q/T)];
    single+=2*mul(mul(a,a),mul(W,f))/(j+1);
 }
 // Upper sum over charge primes. Reuse one affine coefficient per cutoff.
 L charge=0, maxCost=0;
 L delta=l>=16*R?9997:9990;
 for(int j=B;delta*I(j)*Q<10000*I(y)*B;j++){
    L t=j*Q/B,t1=up((j+1)*Q,B);
    int i=law.idx(v0-t1,l,h);
    assert(i>0 && i<=law.N);
    if(cost[i]<0){
        L C=law.C[i],M=law.M[i];
        L mu=down(I(M)*Q,C);
        assert(C>=Q/10 && mu<3*Q);
        L k=0;
        for(int r=1;r<=min(i,B);r++){
            L b=law.C[i-r];
            I den=I(law.M[i-r])*Q+I(r*Q/B-mu)*b;
            I num=I(b+Q/1000000)*Q-I(Q-ar[r])*C;
            if(num<=0 && den>=0)continue;
            assert(den>=Q && num>0);
            L req=up(num,Q);
            if(I(req)*Q>I(k)*(den/Q))k=ceilratio(req,den/Q);
        }
        assert(k<=Q && I(k)*(up(i*Q,B)-mu)<=I(Q)*Q);
        L var=law.U[i]-mul(mul(mu,mu),C);
        assert(var>=0);
        L norm=C+hi(hi(k,k),var)+Q/250000;
        cost[i]=ceilratio(hi(Q+Q/100000,norm),mul(C,C));
    }
    maxCost=max(maxCost,cost[i]);
    charge+=up(2*I(hi(Q-down(delta*I(t)*Q,10000*y),cost[i])),j);
 }
 assert(maxCost<=8*Q);
 L loss=up(I(170)*R*Q,1000*l);
 L diff=benefit+single-charge-loss;
 printf("%lld %lld %d %lld %lld %lld %lld %lld\n",l,h,B,benefit,single,charge,loss,diff);
 fflush(stdout);
 // Change the bad threshold from 5 to 4 with identical weights.
 // The no-hit contribution alone falls by over 0.98.
 assert(D[v0/(Q/T)]<Q/50 && diff<98*Q/100);
 return diff;
}
int main(){
 FILE *in=fopen("initial.txt","r");assert(in);
 for(int i=0;i<25;i++)assert(fscanf(in,"%lld%lld%lld%lld",&p[i],&lg[i],&wlo[i],&whi[i])==4);
 tables();
 FILE *out=fopen("deficit.out","w");assert(out);
 for(int i=0;i<=N;i++)fprintf(out,"%d %lld\n",i,D[i]);
 int status=fclose(out);assert(status==0);
 puts("L H B base singleton charge loss margin");
 L worst=Q,whole=Q;
 int count=0;
 auto block=[&](int B,L l,L h){
    Law law(B,l,h);
    worst=min(worst,score(B,l,h,false,law));
    whole=min(whole,score(B,l,h,true,law));
    count++;
 };
 for(L l=12*R;l<1500*R;){
    L h=l*102/100;
    int B=l<40*R?1700:l<100*R?2200:3200;
    block(B,l,h);l=h;
 }
 block(18000,1500*R,0);
 printf("blocks %d minimum general %lld full %lld\n",count,worst,whole);
 assert(count==245 && min(worst,whole)>31*Q/10000);
}
