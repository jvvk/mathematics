#include <cstdio>
#include <cassert>
#include <cstring>
#include <algorithm>
using namespace std;
using I=long long;
using B=unsigned char;
constexpr int H=128,L=8192;
int mod(int x){return (x%9+9)%9;}
I run(int *a,int d,I &E){
 int e=a[d],c=0;
 B s[L+H*16],start[16];
 for(int i=0;i<H*d;i++){
  if(i<=d)c+=e*a[d-i];
  int t=c;
  for(int j=1;j<=min(i,d);j++)t-=a[j]*s[i-j];
  s[i]=mod(t);
 }
 memcpy(start,s,d);
 // replace P with the polynomial having roots raised to H
 for(int m=1;m<H;m*=2){
   int b[16]={};
   for(int i=0;i<=d;i++)for(int j=0;j<=d;j++)if(!((i+j)%2))b[(i+j)/2]+=(i%2?-1:1)*a[i]*a[j];
   for(int i=0;i<=d;i++)a[i]=mod(b[i]);
 }
 c=0;for(int j=0;j<=d;j++)c+=e*a[j];c=mod(c);
 E=0;I R=0;int h=H*d;
 for(;;){
   for(int l=h;l<h+L;l+=H){
    unsigned short t[H];
    for(int i=0;i<H;i++)t[i]=c;
    int base=0;
    for(int j=1;j<=d;j++)if(a[j]){
     int v=9-a[j];
     for(int i=0;i<H;i++)t[i]+=v*s[l-j*H+i];
    }
    for(int i=0;i<H;i++)s[l+i]=t[i]%9;
   }
   int upto=L;
   for(int i=0;i<L;i+=32){
    unsigned flag=0;
    for(int j=0;j<32;j++)flag|=(s[i+j+1]==start[0])&(s[i+j+2]==start[1])&(s[i+j+3]==start[2])&(s[i+j+4]==start[3]);
    if(flag){
     for(int j=1;j<=32;j++)if(memcmp(s+i+j,start,d)==0){upto=i+j;break;}
     if(upto!=L)break;
    }
   }
   int v=0;for(int i=0;i<upto;i++)v+=s[i]*(9-s[i]);
   E+=v;R+=upto;
   if(!memcmp(s+upto,start,d))return R;
   memmove(s,s+L,h);
 }
}
int main(){
 int a[17],d=0,count=0,pass=0;
 I steps=0,best=9999999;
 char line[1024];
 while(fgets(line,1024,stdin)){
  char *x=strchr(line,'[');
  d=-1;
  do{int n;int read=sscanf(++x,"%d%n",&a[++d],&n);assert(read==1);x+=n;}while(*x==',');
  assert(d>=4&&d<=14);
  I E,R=run(a,d,E);
  count++;steps+=R;if(E*100000/R<best)best=E*100000/R;
  if(E<=8*R){pass++;fputs(line,stdout);fflush(stdout);}
 }
 fprintf(stderr,"%d tested %d pass %lld min %lld steps\n",count,pass,best,steps);
}
