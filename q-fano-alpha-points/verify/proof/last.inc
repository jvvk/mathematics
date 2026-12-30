// Last case: choose the remaining invariant blocks first, then reduce
// by the centralizer of g in the group preserving the three stars.
#include <ctime>
int part,parts,firstLeaf,lastLeaf;
int raw=0,leaves=0,checked=0;
long long visits=0,worst=0;
vector<int> fixedLines;
bool fixedPlane[11811];
vector<Matrix> centralizer;
vector<int> chosen;
int imagePlane(const Matrix& h,int t){
    const auto& p=planes[t];
    return planeId[h[p[0]]][h[p[1]]][h[p[3]]];
}

// All remaining rows now have size exactly seven. Cache the seven
// column indices contiguously. Same algorithm as Cover::solve.
struct Uniform{
    using Id=unsigned short;
    struct State{Byte deg[1072],live[2304];} state[154];
    struct Row{Id ix[7],n;} row[2304];
    int newIndex[1064],oldIndex[1064];
    void init(const Matrix& g){
        assert(cover.L==1064 && cover.R<=2304);
        // Put line orbits containing a fixed point outside C first.
        // Within each class, prefer greater line indices.
        int k=0;
        for(int pass=1;pass>=0;pass--){
            int i=1064;
            for(int l=2666;l>=0;l--){
                auto [a,b,c]=lines[l];
                if(covered[l] || l>lineId[g[a]][g[b]])continue;
                --i;
                bool outside=false;
                for(int x:lines[l])if(g[x]==x && x>=8)outside=true;
                if(outside==pass){
                    oldIndex[k]=i;newIndex[i]=k;
                    state[0].deg[k++]=cover.state[0].deg[i];
                }
            }
            assert(i==0);
        }
        assert(k==1064);
        memset(state[0].live,1,cover.R);
        for(int t=0;t<cover.R;t++){
            assert(cover.rows[t].size==7);
            for(int j=0;j<7;j++)row[t].ix[j]=newIndex[cover.rows[t].col[j]];
            row[t].n=cover.counts[t];
        }
    }
    bool solve(int d){
        ++cover.nodes;
        if(d==152)return true;
        State &a=state[d],&b=state[d+1];
        Byte m=127;
        for(int i=0;i<1064;i++)m=min(m,a.deg[i]);
        if(!m)return false;
        int v=static_cast<Byte*>(memchr(a.deg,m,1064))-a.deg;
        auto& c=cover.cols[oldIndex[v]];
        for(int k=0;k<c.size;k++){
            int t=c.row[k];if(!a.live[t])continue;
            memcpy(b.deg,a.deg,1064);
            memcpy(b.live,a.live,cover.R);
            b.live[t]=0;
            for(int l:row[t].ix)b.deg[l]=127;
            for(int j=0;j<row[t].n;j++){
                int r=cover.conflict[t][j];
                if(!b.live[r])continue;
                b.live[r]=0;
                for(int l:row[r].ix)--b.deg[l];
            }
            if(solve(d+1))return true;
        }
        return false;
    }
} uniformCover;

void finishFixed(const Matrix& g){
    raw++;
    assert(chosen.size()==16);
    auto s=chosen;sort(s.begin(),s.end());
    for(const auto& h:centralizer){
        auto v=chosen;
        for(int& t:v)t=imagePlane(h,t);
        sort(v.begin(),v.end());
        if(v<s)return;
    }
    int index=leaves++;
    if(index%parts!=part || index<firstLeaf || index>=lastLeaf)return;
    cover.init(g);
    uniformCover.init(g);
    if(uniformCover.solve(0)){
        printf("UNRESOLVED at leaf %d\n",index);exit(1);
    }
    visits+=cover.nodes;worst=max(worst,cover.nodes);
    checked++;
    if(checked%50==0){
        if(checked%250==0)fprintf(stderr,"part %d checked %d nodes %lld seconds %.2f\n",
            part,checked,visits,double(clock())/CLOCKS_PER_SEC);
        printf("through %d checked %d nodes %lld seconds %.3f\n",
            index,checked,visits,double(clock())/CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
void assignFixed(const Matrix& g){
    int best=32,pick=-1;
    for(int l:fixedLines)if(!covered[l]){
        int n=0;
        for(int t:through[l])if(fixedPlane[t] && available(t))n++;
        if(n==0)return;
        if(n<best){best=n;pick=l;}
    }
    if(pick<0){finishFixed(g);return;}
    for(int t:through[pick])if(fixedPlane[t] && available(t)){
        for(int l:incidence[t])covered[l]=true;
        chosen.push_back(t);
        assignFixed(g);
        chosen.pop_back();
        for(int l:incidence[t])covered[l]=false;
    }
}
void lastCase(const Matrix& g,const vector<Matrix>& aut){
    centralizer.clear();
    for(auto& h:aut)if(compose(g,h)==compose(h,g))centralizer.push_back(h);
    fixedLines.clear();
    for(int i=0;i<2667;i++){
        auto [a,b,c]=lines[i];
        if(!covered[i] && lineId[g[a]][g[b]]==i)fixedLines.push_back(i);
    }
    for(int t=0;t<11811;t++)fixedPlane[t]=(imagePlane(g,t)==t);
    assignFixed(g);
    printf("cumulative raw %d leaves %d checked %d nodes %lld\n",raw,leaves,checked,visits);
    fflush(stdout);
}
