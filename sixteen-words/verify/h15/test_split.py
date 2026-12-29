"""Run differential tests on the actual recursive search from split.cpp."""
import signal,subprocess
from pathlib import Path
signal.alarm(93)
s=Path('split.cpp').read_text()
a=s.index('void found(')
b=s.index('// Rows are ordered',a)
s=s[:a]+'void found(int){throw 1;}\n'+s[b:]
s=s[:s.index('int main(')]+r'''
int main(){
 alarm(70); part=0;parts=1;seconds_limit=65;
 init();
 vector<int> given={3,62,204,255,390,425,496,527,598,633,768,819,961,1020};
 // Verify the hand-coded list against an exhaustive greedy check first.
 R all=start;
 for(int v:given)for(int h=0;h<nw;h++)all[h]&=miss[v][h];
 for(U w:all)assert(!w);
 budget=14;
 int pos=0;
 for(int m=0;m<(1<<14);m++)if(__builtin_popcount(m)==11){
   B available;available.set();available.reset(0);available.reset(1023);
   R rem=start;
   for(int j=0;j<14;j++)if(m>>j&1){
     int v=given[j];available.reset(v);
     for(int h=0;h<nw;h++)rem[h]&=miss[v][h];
   }
   try{solve(11,available,rem,0);abort();}catch(int){pos++;}
 }
 cout<<"known positive cases passed "<<pos<<endl;
 // Exhaustively enumerate subsets in 100000 small set systems.
 mt19937 g(7890);
 int yes=0,no=0;
 nw=1;
 for(int trial=0;trial<100000;trial++){
   int r=1+g()%25,c=3+g()%9;
   int p=3+g()%3;
   budget=p;
   vector<int> v;
   B av;
   while(v.size()<c){
     int j=1+g()%1022;
     if(!av[j])av.set(j),v.push_back(j);
   }
   R rem{};rem[0]=(U(1)<<r)-1;
   for(int i=0;i<r;i++){
     mask[i]=B{};listcol[i].clear();
     for(int j:v)if(g()%10<4)mask[i].set(j),listcol[i].push_back(j);
   }
   for(int j:v){
      miss[j][0]=rem[0];
      for(int i=0;i<r;i++)if(mask[i][j])miss[j][0]^=U(1)<<i;
   }
   bool possible=false;
   for(int set=0;set<(1<<c);set++)if(__builtin_popcount(set)<=p){
     U w=rem[0];for(int l=0;l<c;l++)if(set>>l&1)w&=miss[v[l]][0];
     if(!w){possible=true;break;}
   }
   bool got=false;
   try{solve(0,av,rem,0);}catch(int){got=true;}
   assert(got==possible);
   if(got)yes++;else no++;
 }
 cout<<"small set systems passed "<<yes<<" yes "<<no<<" no"<<endl;
}
'''
p=Path('test_driver.cpp')
p.write_text(s)
subprocess.run(['clang++','-std=c++17','-O3','-mcpu=native',str(p),'-o','test_driver'],timeout=20,check=True)
subprocess.run(['./test_driver'],timeout=70,check=True)
