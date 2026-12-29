/* Compute the sum of maximal contacts with the long sides.
   Reuses table.cpp's enumeration. */
#define main inventory_main
#include "table.cpp"
#undef main
#include <numeric>
#include <string>

// Test each transverse offset. One blank row at either end.
int filtered(const Shape &s,int w){
 int best=-1;
 // Reversing either axis preserves both the test and the objective.
 for(int op:{0,4}){
    Shape t=transform(s,op);
    int span=0;
    for(int c:t)span=max(span,c%16+1);
    int area=w*(t.back()/16+3);
    for(int left=0;left+span<=w;++left){
       vector<int> label(area);
       int contacts=0;
       for(int c:t){
          int x=left+c%16;
          label[(c/16+1)*w+x]=-1;
          contacts+=(x==0||x==w-1);
       }
       // Merge adjacent empty cells by relabelling components.
       for(int i=0;i<area;++i)if(label[i]==0){
          int a=i%w?label[i-1]:-1;
          int b=i>=w?label[i-w]:-1;
          label[i]=a>0?a:(b>0?b:i+1);
          if(a>0 && b>0 && a!=b)
             replace(label.begin(),label.begin()+i,b,a);
       }
       vector<int> sizes(area+1);
       for(int id:label)if(id>0)sizes[id]++;
       bool ok=true;
       for(int z:sizes)if(z%gcd(K,w))ok=false;
       if(ok)best=max(best,contacts);
    }
 }
 return best;
}

int main(int argc,char **argv){
 alarm(180);
 bool test=argc==3 && string(argv[2])=="--components";
 if(argc!=2 && !test)return 1;
 int w=atoi(argv[1]); if(w<2||w>K)return 1;
 int p=root;marked[p]=true;grow(&p,1,0);
 long long count[K+1]={},total=0,wide=0;
 for(auto &s:all){
   int best=test?filtered(s,w):-1;
   if(!test)for(int axis:{1,16}){
      int hi=0;
      for(int c:s)hi=max(hi,c/axis%16);
      if(hi>=w)continue;
      int a=0,b=0;
      for(int c:s){a+=c/axis%16==0;b+=c/axis%16==hi;}
      best=max(best,hi==w-1?a+b:max(a,b));
   }
   if(best<0){wide++;continue;}
   count[best]++;total+=best;
 }
 printf("n=%d width=%d pieces=%zu no_placement=%lld\n",K,w,all.size(),wide);
 for(int i=0;i<=K;i++)if(count[i])printf("%d:%lld ",i,count[i]);
 long long area=K*all.size();
 printf("\narea=%lld contact_bound=%lld ",area,total);
 if(area%w==0)printf("required=%lld deficit=%lld\n",2*area/w,2*area/w-total);
 else puts("nonintegral height");
 return 0;
}

