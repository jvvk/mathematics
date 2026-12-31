// Example decoder for the checked proof.txt. All output labels are one-based.
// Build with c++ -std=c++17 -O3 construct.cpp -o construct
// ./construct 1000000        prints the necklace
// ./construct --check 385 473 15360 1000000   prints test results only
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Path=vector<int>;
const int T=1920, N=15360;
vector<Path> rows;
void check(bool b){if(!b)throw runtime_error("verification failed");}

struct Series{
    int offset,first,now;
    Path path;
    Series(int start_row,int start):offset(start_row),first(start),now(start-1){}
    Path get(int size){
        if(now>size || now<first){path=rows.at(offset);now=first;}
        while(now<size){
            ++now;
            for(int i:rows.at(offset+now-first))
                if(i==-1)path.push_back(now-1);
                else reverse(path.begin()+i+1,path.end());
        }
        return path;
    }
};
const int len=N-T+1, small=40+2*len+2*(N-T)+1;
Series G(40,T), H(40+len,T), B(40+2*len,2*T), F(small+565,950);
int count8(int n,int i){return (n+7-i)/8;}
Path expand(char type,int m,int n){
    // B indices are encoded as 2*x for the left and 2*x+1 for the right.
    if(type=='B'&&m<n){
        Path p=expand('B',n,m);
        for(int &x:p)x^=1;
        return p;
    }
    if(n<N){
        if(type=='B')return B.get(m+n);
        if(type=='G')return G.get(n);
        if(type=='H')return H.get(n);
        return F.get(n);
    }
    int idx=type=='B'?2*(m%8)+(m-n):type=='H'?16+n%8:type=='G'?24+n%8:32+n%8;
    int stop=type=='B'?2*T:T;
    const Path &pattern=rows.at(idx);
    Path out;
    for(size_t j=0;j<pattern.size();j++){
        int token=pattern[j];
        if(token<stop){out.push_back(token);continue;}
        check(pattern.at(++j)==(token^1));
        int i=(token-stop)/2;
        Path p;
        if((type=='G'||type=='F')&&i>=3){
            int r=i==3?3:7, k=count8(n,r);
            p=expand(i==3?'H':'G',k,k);
            for(int &x:p)x=8*x+r;
        }else{
            int r=i, s=(type=='H'||type=='B'?7:6)-i;
            p=expand('B',count8(m,r),count8(n,s));
            for(int &x:p){
                int val=8*(x/2)+(x%2?s:r);
                x=(type=='B'?2*val+x%2:val);
            }
        }
        if(token%2)reverse(p.begin(),p.end());
        out.insert(out.end(),p.begin(),p.end());
    }
    return out;
}
int main(int argc,char**argv){
    ifstream in("proof.txt");
    string line;
    while(getline(in,line)){
        rows.emplace_back();
        istringstream stream(line);
        int x;while(stream>>x)rows.back().push_back(x);
    }
    check(rows.size()==68778);
    bool test=argc>1&&string(argv[1])=="--check";
    for(int j=test?2:1;j<argc;j++){
        int n=stoi(argv[j]);check(n>=385&&n<=100000000);
        Path p;
        if(n<950)p=rows.at(small+n-385);
        else{p=expand('F',n,n);for(int &x:p)++x;}
        check(p.size()==n);
        vector<bool> seen(n+1),cube(2*n+1);
        for(int i=1;i*i*i<=2*n;i++)cube[i*i*i]=true;
        for(int x:p){check(x>=1&&x<=n&&!seen[x]);seen[x]=true;}
        for(int i=0;i<n-1+(n>=473);i++)check(cube[p[i]+p[(i+1)%n]]);
        if(test)cout<<n<<(n>=473?" necklace":" chain")<<" OK\n";
        else{for(int x:p)cout<<x<<' ';cout<<'\n';}
    }
}
