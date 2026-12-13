"""Second, separately written audit (C++17), n = 5..9. Hexagon accepts only Python among scripts,
so the C++ source is embedded here verbatim. Running this file writes audit.cpp, compiles it with
clang++ -std=c++17 -O3 (or c++ if clang++ is absent) and runs it; compare with audit_cpp.log."""
import pathlib, shutil, subprocess, sys
SRC = r"""// Exhaustive structural audit. Labels 0..n-1, bit 8*i+j is cut (i+1,j+1).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using Bits=uint64_t;
using Wide=unsigned __int128;
using Count=long long;
string decimal(Wide x){return x<10?string(1,'0'+x):decimal(x/10)+char('0'+x%10);}
int n,a,b;
Bits test, box[9][9][9][9];
Bits bit(int i,int j){return Bits(1)<<(8*i+j);}
void prepare(){
    test=0;
    for(int i=0;i<n-1;i++)for(int j=0;j<n-1;j++)if((i+j)%2==0)test|=bit(i,j);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)for(int l=0;l<n;l++){
        Bits s=0;
        for(int r=min(i,j);r<max(i,j);r++)
          for(int c=min(k,l);c<max(k,l);c++)s|=bit(r,c);
        box[i][j][k][l]=s;
    }
}
struct Weight {
    Bits level[5]={}; // cuts of exponent >= 1, ..., >= 4
    int d=0; // degree in 1+t at the test specialization
    Weight(const int *p){
        for(int k=1;k<n;k++){
            int nw=0, count[10]={};
            for(int i=0;i<k;i++)count[p[i]]=1;
            for(int l=1;l<n;l++){
                nw+=count[l-1];
                int se=n-k-l+nw;
                int e=min(nw,se);
                Bits z=bit(k-1,l-1);
                for(int t=0;t<e;t++)level[t]|=z;
                if(z&test)d+=e;
            }
        }
        assert(d<=90);
    }
    void use(Bits z){
        assert(!(z&~level[0]));
        for(int j=0;j<4;j++)level[j]=(level[j]&~z)|(level[j+1]&z);
        d-=__builtin_popcountll(z&test);
    }
};
Wide blocked(Weight w, Bits *R, int m){
    Wide val=1;
    for(int t=0;t<m;t++){
        w.use(R[t]);
        val*=(Wide(1)<<__builtin_popcountll(R[t]&test))-1;
    }
    return val<<w.d;
}
void solve(){
    Count fact=1;
    int x[10];
    for(int i=0;i<n;i++){x[i]=i;fact*=i+1;}
    Count sends=0, receives=0, recycled=0, shrinks=0, skipped=0;
    Wide positive=0,negative=0,incoming=0;
    Count hist[100]={};
    do {
        // First enumeration: one marked long cycle.
        int s[10];
        for(int i=0;i<n;i++)s[x[i]]=x[(i+1)%n];
        Weight src(s);
        negative+=Wide(1)<<src.d;
        hist[src.d]--;
        Weight rem=src;
        for(int t=0;t<n;t++){
            int u=x[t],v=x[(t+b)%n];
            sends++;
            if((u-v)*(s[u]-s[v])<0)break;
            rem.use(box[u][v][s[u]][s[v]]);
            assert(t<n-1);
        }
        // Second enumeration: two rooted cycles in specified order.
        int p[10];
        for(int i=0;i<a;i++)p[x[i]]=x[(i+1)%a];
        for(int i=0;i<b;i++)p[x[a+i]]=x[a+(i+1)%b];
        Weight dst(p);
        hist[dst.d]++;
        Wide balance=Wide(1)<<dst.d;
        positive+=balance;
        Bits prev[10]={}, used=0;
        int last=-1;
        bool crossed=false;
        for(int m=0;m<n;m++){
            int u=x[m%a],v=x[a+m%b];
            bool parallel=(u-v)*(p[u]-p[v])>0;
            Bits current=box[u][v][p[u]][p[v]];
            // Invert the proposed switch and explicitly rewind the marks.
            int inv[10];
            copy(p,p+n,s);
            swap(s[u],s[v]);
            for(int k=0;k<n;k++)inv[s[k]]=k;
            int i=u,j=v; Bits R[10];
            bool eligible=true;
            for(int t=m-1;t>=0;t--){
                int ii=inv[i],jj=inv[j];
                assert(ii==(m-t<a ? x[t%a] : x[a+(t+a)%b]));
                assert(jj==(m-t<b ? x[a+t%b] : x[(t+b)%a]));
                if((ii-jj)*(i-j)<0)eligible=false;
                R[t]=box[ii][jj][i][j]; i=ii;j=jj;
            }
            int h=i;
            for(int k=0;k<b;k++)h=s[h];
            assert(h==j);
            if(crossed){assert(!eligible);continue;}
            if(eligible){
                receives++;
                if(last>=0){
                    for(int t=0;t<=last;t++){
                        assert(!(R[t]&~prev[t]));
                        shrinks+=R[t]!=prev[t];
                    }
                }
                Weight w(s);
                if(!parallel)w.use(current);
                Weight z=dst;
                if(parallel)z.use(current);
                assert(equal(w.level,w.level+4,z.level));
                Wide before=blocked(dst,R,m);
                assert(balance>=before);
                Wide load=blocked(w,R,m);
                incoming+=load;
                assert(balance>=load);balance-=load;
                if(parallel){
                    R[m]=current;
                    assert(before-load==blocked(dst,R,m+1));
                    copy(R,R+m+1,prev);
                    last=m;
                }else assert(before==load);
            }else skipped++;
            if(!parallel){crossed=true;continue;}
            if(current&used)recycled++;
            used|=current;
        }
    } while(next_permutation(x,x+n));
    assert(sends==receives && incoming==negative && positive>=negative);
    // Independent binomial transform of test specialization.
    __int128 coeff[100]={};
    for(int d=0;d<=90;d++){
        __int128 c=1;
        for(int i=0;i<=d;i++){
            coeff[i]+=hist[d]*c;
            c=c*(d-i)/(i+1);
        }
    }
    int lo=-1,hi=-1;
    Wide val=0;
    for(int i=0;i<=90;i++){
        assert(coeff[i]>=0);
        if(coeff[i]){if(lo<0)lo=i;hi=i;}
        val+=coeff[i];
    }
    assert(val==positive-negative && lo==b);
    cout<<n<<" "<<a<<" "<<b<<" "<<fact<<" "<<sends<<" "<<skipped<<" "<<shrinks<<" "<<recycled<<" "<<lo<<" "<<hi<<" "<<decimal(val)<<endl;
}
int main(){
    cout<<"n a b roots_per_side transfers skipped strict_shrinks overlapping_steps min_deg max_deg G_checkerboard(1)"<<endl;
    for(n=5;n<=9;n++){
        prepare();
        for(b=2;b*2<n;b++){a=n-b;solve();}
    }
}
"""
here = pathlib.Path(__file__).resolve().parent
(here / "audit.cpp").write_text(SRC)
cxx = shutil.which("clang++") or shutil.which("c++")
subprocess.run([cxx, "-std=c++17", "-O3", str(here / "audit.cpp"), "-o", str(here / "audit_cpp_bin")], check=True)
sys.exit(subprocess.run([str(here / "audit_cpp_bin")]).returncode)
