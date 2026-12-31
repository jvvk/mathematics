#include<cstdio>
#include<cstring>
#include<cassert>
#include<algorithm>
using namespace std;
using I=long long;
int main(int argc,char**argv){
 int m=atoi(argv[1]),k=atoi(argv[2]);assert(k%m==0);
 char line[1024];
 while(fgets(line,1024,stdin)){
 int a[16],s[16],b[16],c=0,d=-1;
 char*x=strchr(line,'[');
 do{int n;int r=sscanf(++x,"%d%n",&a[++d],&n);assert(r==1);x+=n;}while(*x==',');
 int e=a[d];
 for(int i=0;i<d;i++){
   c+=e*a[d-i];int t=c;
   for(int j=1;j<=i;j++)t-=a[j]*s[i-j];
   b[i]=s[i]=(t%m+m)%m;
 }
 c=(c+e)%m+200*m;
 I E=0,R=0;
 do{
    int t=c;for(int j=0;j<d;j++)t-=a[d-j]*s[j];
    t%=m;int j=min(t,m-t);
    E+=j*(k-j);R++;
    memmove(s,s+1,(d-1)*sizeof(int));s[d-1]=t;
 }while(memcmp(s,b,d*sizeof(int)));
 printf("%.9s %d %d %lld %lld %s\n",line,m,k,R,E,E>R*(k-1)?"excluded":"open");fflush(stdout);
 }
}
