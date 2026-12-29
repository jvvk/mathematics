#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <unistd.h>
using namespace std;
#ifndef SIZE
#define SIZE 14
#endif
constexpr int K=SIZE,B=2*K+5,Z=B*B;
using Shape=array<unsigned char,K>;
int D[]={1,-1,B,-B};
bool marked[Z],filled[Z];
int points[K];
vector<Shape> all;
Shape transform(const Shape &s,int op){
   Shape out;
   int mx=99,my=99;
   for(int i=0;i<K;i++){
     int x=s[i]/16,y=s[i]%16;
     if(op&4)swap(x,y);
     if(op&1)x=15-x;
     if(op&2)y=15-y;
     mx=min(mx,x);my=min(my,y);out[i]=16*x+y;
   }
   for(auto &v:out)v-=mx*16+my;
   sort(out.begin(),out.end());
   return out;
}
void record(){
   Shape s;int lo=99;
   for(int c:points)lo=min(lo,c%B);
   for(int i=0;i<K;i++)s[i]=16*(points[i]/B-1)+points[i]%B-lo;
   sort(s.begin(),s.end());
   for(int j=1;j<8;j++)if(transform(s,j)<s)return;
   int q[Z],h=0,t=0;
   int w=0;for(int c:s)w=max(w,c%16+3);
   int a=w*(s.back()/16+3);
   fill(filled,filled+a,false);
   for(int c:s)filled[(c/16+1)*w+c%16+1]=true;
   q[t++]=0;filled[0]=true;
   auto push=[&](int p){if(!filled[p]){filled[p]=true;q[t++]=p;}};
   while(h<t){
     int p=q[h++];
     if(p>=w)push(p-w);
     if(p+w<a)push(p+w);
     if(p%w>0)push(p-1);
     if(p%w+1<w)push(p+1);
   }
   if(t+K==a)all.push_back(s);
}
constexpr int root=B+K+1;
void grow(int *fringe,int len,int i){
   int v[4*K+1];copy(fringe,fringe+len,v);
   while(len){
      int c=v[--len];points[i]=c;
      if(i==K-1){record();continue;}
      int a=len;
      for(int d:D){
        int r=c+d;
        if(r>=root&&!marked[r]){marked[r]=true;v[a++]=r;}
      }
      grow(v,a,i+1);
      while(a>len)marked[v[--a]]=false;
   }
}
int main(){
 alarm(200);int p=root;marked[root]=true;grow(&p,1,0);sort(all.begin(),all.end());
 fprintf(stderr,"%zu free hole-free shapes\n",all.size());
 int id=0;
 for(auto &s:all){
    Shape v[8];for(int i=0;i<8;i++)v[i]=transform(s,i);
    sort(v,v+8);
    for(int j=0;j<8;j++)if(!j||v[j]!=v[j-1]){
      printf("%d",id);
      for(int c:v[j])printf(" %d %d",c/16,c%16);puts("");
    }
    if(++id%100000==0)fprintf(stderr,"%d\n",id);
 }
 return 0;
}
