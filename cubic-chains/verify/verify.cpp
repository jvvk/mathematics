// Independent certificate reader. No search. Compile with C++17.
#include <iostream>
#include <sstream>
#include <algorithm>
#include <vector>
#include <cstdlib>
using namespace std;
using Row=vector<int>;
const int L=240, T=1920, N=15360;
int line_no=0;
void require(bool b){
    if(!b){cerr<<"REJECT on line "<<line_no<<"\n"; exit(1);}
}
Row readrow(){
    ++line_no;
    string s;require(bool(getline(cin,s)));
    istringstream in(s); Row a;
    while((in>>ws)&&!in.eof()){int x; require(bool(in>>x)); a.push_back(x);}
    return a;
}
bool cube[100000];
bool edge(char type,int x,int y){
    if(type=='B')return (x%2!=y%2)&&cube[x/2+y/2+1];
    return cube[x+y+(type=='H'?1:2)];
}
void permutation(const Row &p,int first,int stop){
    require(int(p.size())==stop-first);
    Row used(stop);
    for(int x:p){require(x>=first&&x<stop); require(++used[x]==1);}
}
// Number of indices in [0,n) of residue r modulo 8.
int count8(int n,int r){return (n+7-r)/8;}
void skeleton(char k,int m,int n){
    int f=k=='B'?2:1;
    int first=k=='F'?0:f*L, stop=f*T;
    Row values;
    for(int x=0;x<stop;x++)values.push_back(x);
    // Encode the two ports of each child by consecutive tokens.
    for(int r=0;r<(k=='B'?8:k=='H'?4:3);r++){
        int s=(k=='G'||k=='F'?6:7)-r;
        int a=count8(m,r), b=count8(n,s);
        require(abs(a-b)<=1);
        int left=f*(8*240+r), right=f*(8*240+s)+(f-1);
        values.push_back(a>=b?left:right);
        values.push_back((b>=a?right:left)+8*f);
    }
    if(k=='G'||k=='F'){
        for(int r:{3,7}){
            values.push_back(8*240+r); values.push_back(8*241+r);
        }
    }
    Row p=readrow();permutation(p,first,values.size());
    if(k!='F'){
        require(p.front()==f*240);
        require(p.back()==f*241+(k=='B'&&m==n));
    }
    Row position(values.size());
    for(int i=0;i<p.size();i++)position[p[i]]=i;
    for(int x=stop;x<values.size();x+=2)require(abs(position[x]-position[x+1])==1);
    for(int i=0;i+1<p.size()||(k=='F'&&i<p.size());i++){
        int x=p[i],y=p[(i+1)%p.size()];
        if(x>=stop&&y==(x^1))continue;
        require(edge(k,values[x],values[y]));
    }
}
void series(char k,int start,int end){
    int f=k=='B'?2:1, first=k=='F'?0:f*L;
    Row path=readrow();
    for(int stop=start;stop<=end;stop++){
        if(stop>start){
            int added=0;
            for(int j:readrow()){
                if(j==-1){path.push_back(stop-1);added++;}
                else{
                    require(j>=0&&j<int(path.size()));
                    reverse(path.begin()+j+1,path.end());
                }
            }
            require(added==1);
        }
        permutation(path,first,stop);
        if(k=='F') require(edge(k,path.back(),path.front()));
        else{
            require(path.front()==f*240);
            require(path.back()==f*241+(k=='B'&&stop%2==0));
        }
        for(int i=1;i<path.size();i++)require(edge(k,path[i-1],path[i]));
    }
    cout<<k<<" "<<end-start+1<<" verified\n";
}
int main(){
    for(int i=1;i*i*i<100000;i++)cube[i*i*i]=true;
    for(char k:{'B','H','G','F'})
        for(int r=0;r<8;r++){
            skeleton(k,N+r,N+r);
            if(k=='B')skeleton(k,N+r+(r==0?8:0),N+r+(r==0?8:0)-1);
        }
    cout<<"40 skeletons verified\n";
    series('G',T,N);series('H',T,N);series('B',2*T,2*N);
    for(int n=385;n<=949;n++){
        Row p=readrow();
        permutation(p,1,n+1);
        for(int i=1;i<n;i++)require(cube[p[i-1]+p[i]]);
        if(n>=473)require(cube[p.back()+p.front()]);
    }
    cout<<"385..472 chains and 473..949 necklaces verified\n";
    series('F',950,N-1);
    require(cin.peek()==EOF);
    cout<<"ACCEPT "<<line_no<<" lines\n";
}
