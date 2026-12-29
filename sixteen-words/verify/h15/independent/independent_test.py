from pathlib import Path
from subprocess import run

s = Path("independent.cpp").read_text()
s = s[:s.index(" cout<<\"found")] + " throw p;\n}\n" + s[s.index("// Return the union"):s.index("int main(")]
s += r"""
int col[]={63,64,127,128,1022};
int idx[]={62,63,64,65,126,127,128,129,190,22879};
int prob[10];
long long yesCount,noCount;
void enumerate(int k,int lo){
 Rows t{};t.end=L;
 for(int j:col)for(W& a:covers[j])a=0;
 for(int i=0;i<k;i++){
  int h=idx[i]/64;W bit=W(1)<<(idx[i]%64);
  t.w[h]|=bit;
  row[idx[i]]=Set{};
  for(int b=0;b<5;b++)if(prob[i]>>b&1){
   row[idx[i]].add(col[b]);covers[col[b]][h]|=bit;
  }
 }
 for(int av=0;av<32;av++){
  Set a;
  for(int i=0;i<5;i++)if(av>>i&1)a.add(col[i]);
  int cost=6;
  for(int u=0;u<32;u++)if(!(u&~av)){
   int i=0;while(i<k&&(prob[i]&u))i++;
   if(i==k)cost=min(cost,pc(u));
  }
  for(int p=0;p<=5;p++){
   bool success=false;
   try{run(p,t,a,perm[0]);}catch(int q){
    success=true;
    for(int i=0;i<k;i++){
     bool hit=false;
     for(int b=q;b<p;b++){assert(a.has(path[b]));if(row[idx[i]].has(path[b]))hit=true;}
     assert(hit);
    }
   }
   assert(success==(cost<=p));
   if(success)yesCount++;else noCount++;
  }
 }
 for(int m=lo;m<32;m++){
  int i=0;while(i<k&&(m&prob[i])!=prob[i])i++;
  if(i==k){assert(k<10);prob[k]=m;enumerate(k+1,m+1);}
 }
}
int main(){
 init();
 int given[]={3,62,204,255,390,425,496,527,598,633,768,819,961,1020};
 Set candidates=normal;
 for(int j:two){
  candidates.add(perm[j]);
  for(int i=0;i<22880;i++)if(covers[perm[j]][i/64]>>(i%64)&1)row[i].add(perm[j]);
 }
 int passed=0;
 for(int m=0;m<16384;m++)if(pc(m)==3){
  Rows t=all;Set a=candidates;
  for(int i=0;i<14;i++)if(!(m>>i&1)){
   int j=perm[given[i]];a.del(j);
   for(int h=0;h<L;h++)t.w[h]&=~covers[j][h];
  }
  try{run(3,t,a,perm[0]);abort();}
  catch(int q){
   for(int i=q;i<3;i++){
    assert(a.has(path[i]));
    for(int h=0;h<L;h++)t.w[h]&=~covers[path[i]][h];
   }
   for(W w:t.w)assert(!w);
   passed++;
  }
 }
 cout<<"verified completions "<<passed<<endl;
 enumerate(0,0);
 cout<<"small cases "<<yesCount+noCount<<" yes "<<yesCount<<" no "<<noCount<<endl;
}
"""
Path("independent_test.cpp").write_text(s)
run(["clang++","-O3","-std=c++17","-mcpu=native","-fsanitize=undefined","-fno-sanitize-recover=all","independent_test.cpp","-o","independent_test"],check=True)
run(["./independent_test"],check=True)
