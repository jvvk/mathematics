#include<cstdio>
#include<cstring>
#include<cassert>
#include<algorithm>
#include<vector>
#include<numeric>
using namespace std;
using I=long long;
int a[16],d;
vector<int> series(int m){
 int s[16],b[16],c=0,e=a[d];
 for(int i=0;i<d;i++){
   c+=e*a[d-i];int t=c;
   for(int j=1;j<=i;j++)t-=a[j]*s[i-j];
   b[i]=s[i]=(t%m+m)%m;
 }
 c=(c+e)%m+200*m;
 vector<int>v;
 do{
    v.push_back(s[0]);
    int t=c;for(int j=0;j<d;j++)t-=a[d-j]*s[j];
    memmove(s,s+1,(d-1)*sizeof(int));s[d-1]=t%m;
 }while(memcmp(s,b,d*sizeof(int)));
 return v;
}
int main(){
 char line[1024];
 while(fgets(line,1024,stdin)){
 d=-1;
 char*x=strchr(line,'[');
 do{int n;int r=sscanf(++x,"%d%n",&a[++d],&n);assert(r==1);x+=n;}while(*x==',');
 auto v=series(2),w=series(3);
 I g=gcd(v.size(),w.size()),E=0,R=I(v.size())*w.size()/g;
 for(int i=0;i<g;i++){
    I r[2]={},s[3]={};
    for(int j=i;j<v.size();j+=g)r[v[j]]++;
    for(int j=i;j<w.size();j+=g)s[w[j]]++;
    for(int j=0;j<6;j++){int b=min(j,6-j);E+=b*(12-b)*r[j%2]*s[j%3];}
 }
 printf("%.9s 6 12 %lld %lld %s\n",line,R,E,E>R*11?"excluded":"open");
 }
}
