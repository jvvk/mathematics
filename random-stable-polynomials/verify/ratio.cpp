// Numerical only. HMC in the coordinates t_j = tanh(x_j).
#include <cmath>
#include <random>
#include <algorithm>
#include <cstdio>
using namespace std;
constexpr int M=258;
using Vec=double[M];
mt19937_64 rng(21345);
normal_distribution<> normal;
uniform_real_distribution<> uniform;
int n;
double constant_term;
Vec t,a[M],g,tmp;
double density(const Vec x,Vec grad,double &obs){
    a[0][0]=1;
    double logp=0;
    for(int j=1;j<=n;j++){
        double u=t[j]=tanh(x[j]);
        logp+=(j/2+1)*log1p(u)+((j-1)/2+1)*log1p(-u);
        grad[j]=(j%2==0)-(j+1)*u;
        a[j][0]=1;a[j][j]=u;
        for(int k=1;k<j;k++)a[j][k]=a[j-1][k]+u*a[j-1][j-k];
    }
    double s=0,p=0,m=0;
    for(int k=0;k<=n;k++){
        double v=a[n][k],w=a[n][n-k];s+=v*v;p+=(v+w)*(v+w);m+=(v-w)*(v-w);
    }
    p/=pow(1+t[n],2);m/=pow(1-t[n],2);
    obs=exp(constant_term+.5*((n/2+1)*log(p)+((n-1)/2+1)*log(m)-n*log(p+m)));
    logp-=(n+1)*.5*log(s);
    for(int k=0;k<=n;k++)g[k]=-(n+1)*a[n][k]/s;
    for(int j=n;j>0;j--){
        double d=0;
        for(int k=0;k<j;k++){
            d+=g[j-k]*a[j-1][k];
            tmp[k]=g[k]+t[j]*g[j-k];
        }
        grad[j]+=d*(1-t[j]*t[j]);
        copy(tmp,tmp+j,g);
    }
    return logp;
}
int main(){
    for(int degree:{2,3,4,7,8,15,16,31,32,63,64,127,128,255,256}){
        n=degree;
        constant_term=.5*log(4*acos(-1.))+lgamma(.5*n)-lgamma(.5*(n/2+1))-lgamma(.5*((n-1)/2+1));
        const int C=12, steps=1000;
        int acc=0;double sum=0,sq=0;
        for(int chain=0;chain<C;chain++){
            Vec x={},grad,y,gy,v;
            for(int i=1;i<=n;i++)x[i]=.65*normal(rng)/sqrt(n);
            double obs,val=density(x,grad,obs);
            double avg=0;
            for(int step=-200;step<steps;step++){
                double h=.32/pow(n,.625);
                int len=5+int(uniform(rng)*7);
                double delta=-val;
                for(int i=1;i<=n;i++){
                    y[i]=x[i];gy[i]=grad[i];v[i]=normal(rng);
                    delta+=.5*v[i]*v[i];
                }
                double val2,obs2;
                for(int j=0;j<len;j++){
                    for(int i=1;i<=n;i++){v[i]+=.5*h*gy[i];y[i]+=h*v[i];}
                    val2=density(y,gy,obs2);
                    for(int i=1;i<=n;i++)v[i]+=.5*h*gy[i];
                }
                delta+=val2;
                for(int i=1;i<=n;i++)delta-=.5*v[i]*v[i];
                if(delta>log(uniform(rng))){
                    val=val2;obs=obs2;
                    copy(y+1,y+n+1,x+1);copy(gy+1,gy+n+1,grad+1);
                    if(step>=0)acc++;
                }
                if(step>=0)avg+=obs;
            }
            avg/=steps;sum+=avg;sq+=avg*avg;
        }
        double mu=sum/C;
        printf("%d %.7f %.7f %.4f\n",n,1/mu,sqrt((sq/C-mu*mu)/(C-1))/(mu*mu),double(acc)/C/steps);fflush(stdout);
    }
}
