// Supplemental result: no involution can preserve a set of four alpha stars.
#define INVOLUTION_CHECK
#include "verify.cpp"
#include <cstring>

struct Cover {
    using Id=unsigned short;
    struct Row{Id col[7],size;};
    struct Column{Id row[31],size;};
    Row rows[11811];
    Column cols[2667];
    struct State{Byte deg[2667],live[11811];} state[382];
    int L,R;
    Id conflict[11811][211];
    int counts[11811];
    long long nodes;

    // One column per residual line orbit. A row is a whole plane
    // orbit. Require every line it touches to be covered just once.
    void init(const Matrix& g){
        L=R=nodes=0;
        int colId[2667],other[2667];
        for(int i=0;i<2667;i++){
            auto [a,b,c]=lines[i];
            int j=other[i]=lineId[g[a]][g[b]];
            assert(covered[i]==covered[j]);
            if(!covered[i] && i<=j){
                colId[i]=colId[j]=L;
                cols[L++].size=0;
            }
        }
        for(int t=0;t<11811;t++)if(available(t)){
            auto &p=planes[t];
            int u=planeId[g[p[0]]][g[p[1]]][g[p[3]]];
            if(u<t)continue;
            assert(available(u));
            if(t!=u){
                bool fail=false;
                for(int i:incidence[t])for(int j:incidence[u])if(i==j)fail=true;
                if(fail)continue;
            }
            Row& r=rows[R];r.size=0;
            for(int i:incidence[t]){
                if(t==u && i>other[i])continue;
                int c=colId[i];
                for(int k=0;k<r.size;k++)assert(r.col[k]!=c);
                r.col[r.size++]=c;
                assert(cols[c].size<31);
                cols[c].row[cols[c].size++]=R;
            }
            assert(r.size==7 || r.size==5);
            state[0].live[R++]=1;
        }
        for(int i=0;i<L;i++)state[0].deg[i]=cols[i].size;
        for(int t=0;t<R;t++){
            int n=0;
            auto& r=rows[t];
            for(int k=0;k<r.size;k++){
                auto& c=cols[r.col[k]];
                for(int j=0;j<c.size;j++)if(c.row[j]!=t)conflict[t][n++]=c.row[j];
            }
            counts[t]=n;
        }
    }
    int solve(int d,int left){
        nodes++;
        assert(d<381);
        if(!left)return 1;
        auto& a=state[d];auto& b=state[d+1];
        Byte m=127;
        for(int i=0;i<L;i++)m=min(m,a.deg[i]);
        if(!m)return 0; assert(m<=31);
        int i=static_cast<Byte*>(memchr(a.deg,m,L))-a.deg;
        const auto& c=cols[i];
        for(int k=0;k<c.size;k++){
            int t=c.row[k];if(!a.live[t])continue;
            memcpy(b.deg,a.deg,L);
            memcpy(b.live,a.live,R);
            b.live[t]=0;
            const auto& q=rows[t];
            for(int j=0;j<q.size;j++)b.deg[q.col[j]]=127;
            for(int j=0;j<counts[t];j++){
                int r=conflict[t][j];
                if(!b.live[r])continue;
                b.live[r]=0;
                const auto &p=rows[r];
                for(int h=0;h<p.size;h++)--b.deg[p.col[h]];
            }
            int ans=solve(d+1,left-q.size);
            if(ans)return ans;
        }
        return 0;
    }
} cover;

#ifndef TRIPLES_ONLY
long long total[5],worst[5];
int cases[5],reps;
void testMap(const Tuple& v,const Matrix& g){
    int size=0;
    for(int x=0;x<128;x++){
        if(g[g[x]]!=x)return;
        size+=g[x]==x;
    }
    if(size!=16)return; // the other ranks are ruled out by counting
    int fixed=0;
    for(int i=0;i<4;i++){
        int j=0;
        while(j<4 && !carries(g,stars[v[i]],stars[v[j]]))j++;
        if(j==4)return;
        fixed+=(i==j);
    }
    cover.init(g);
    if(cover.solve(0,cover.L)){
        printf("UNRESOLVED at representative %d\n",reps);exit(1);
    }
    cases[fixed]++;total[fixed]+=cover.nodes;
    worst[fixed]=max(worst[fixed],cover.nodes);
}
void process(const Tuple& v){
    reps++;
    fill(covered,covered+2667,false);
    for(int i=0;i<4;i++)for(int t:families[v[i]].ids)
        for(int l:incidence[t])covered[l]=true;
    for(int i=0;i<4;i++){
        auto first=i?compose(flip,anchor[v[i]]):anchor[1];
        for(int j=0;j<4;j++)if(j!=i){
            auto g=compose(anchor[imageId(v[j],first)],first);
            assert(carries(g,stars[v[i]],stars[0]) && carries(g,stars[v[j]],stars[1]));
            for(auto& h:group)testMap(v,compose(h,g));
        }
    }
    if(reps%10==0){
        printf("checked %d four-star sets, %d involutions, %lld nodes\n",reps,
               cases[0]+cases[2]+cases[4],total[0]+total[2]+total[4]);
        fflush(stdout);
    }
}
int main(){
    alarm(3600);
    geometry();setup();
    // The ordered-pair stabilizer has order 192 by orbit-stabilizer.
    assert(group.size()==192);
    for(int i=0;i<192;i++){
        assert(carries(group[i],stars[0],stars[0]) && carries(group[i],stars[1],stars[1]));
        for(int j=0;j<i;j++)assert(group[i]!=group[j]);
    }
    for(int i=2;i<int(stars.size());i++){
        Tuple v={0,1,i};
        if(decrease(v,3))continue;
        for(int j:larger[i]){
            v[3]=j;
            if(!decrease(v,4))process(v);
        }
    }
    assert(reps==1043);
    for(int i=0;i<=4;i++)
        printf("fixed %d: %d involutions, %lld nodes, max %lld\n",i,cases[i],total[i],worst[i]);
    puts("PASS");
}
#endif
