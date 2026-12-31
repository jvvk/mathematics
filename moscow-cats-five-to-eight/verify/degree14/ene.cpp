#include <cstdio>
#include <cstring>
#include <cassert>
using namespace std;
using I=long long;
int main(){
 int a[17],b[17],s[17],d=0,count=0,pass=0;
 I steps=0,best=999999;
 char line[1024];
 while(fgets(line,1024,stdin)){
  char *x=strchr(line,'[');
  d=-1;
  do{int n;assert(sscanf(++x,"%d%n",&a[++d],&n)==1);x+=n;}while(*x==',');
  int e=a[d];
  int c=0;
  for(int i=0;i<d;i++){
   c+=e*a[d-i];int t=c;
   for(int j=1;j<=i;j++)t-=a[j]*s[i-j];
   b[i]=s[i]=(t%9+9)%9;
  }
  c=(c+e)%9+9*200;
  for(int i=1;i<=d;i++)a[i]=(a[i]%9+9)%9;
  I E=0,R=0;
  do{
   int t=c;
   for(int j=0;j<d;j++)t-=a[d-j]*s[j];
   t%=9;E+=t*(9-t);R++;
   memmove(s,s+1,(d-1)*sizeof(int));s[d-1]=t;
  }while(memcmp(s,b,d*sizeof(int)));
  count++;steps+=R;if(E*100000/R<best)best=E*100000/R;
  if(E<=8*R){pass++;fputs(line,stdout);fflush(stdout);}
 }
 fprintf(stderr,"%d tested %d pass %lld min %lld steps\n",count,pass,best,steps);
}
