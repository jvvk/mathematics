// With three alpha points and an involution there is a fixed alpha
// point with just five invariant blocks, and two if all three are fixed.
#define TRIPLES_ONLY
#include "involution.cpp"
long long nodes[4][4];
int cases[4][4],reps;
void triple(const Tuple& v,const Matrix& g){
    int size=0;
    for(int x=0;x<128;x++){
        if(g[g[x]]!=x)return;
        size+=g[x]==x;
    }
    if(size!=16)return;
    int fixed=0,fives=0;
    for(int i=0;i<3;i++){
        int j=0;
        while(j<3 && !carries(g,stars[v[i]],stars[v[j]]))j++;
        if(j==3)return;
        if(i==j){
            fixed++;
            int m=0;
            for(int t:families[v[i]].ids){
                const auto& p=planes[t];
                if(planeId[g[p[0]]][g[p[1]]][g[p[3]]]==t)m++;
            }
            assert(m==5 || m==7);
            fives+=m==5;
        }
    }
    cases[fixed][fives]++;
    if(fives>fixed/2)return;
    cover.init(g);
    if(cover.solve(0,cover.L)){
        printf("UNRESOLVED at representative %d\n",reps);exit(1);
    }
    nodes[fixed][fives]+=cover.nodes;
}
int main(){
    alarm(1000);
    geometry();setup();
    assert(group.size()==192);
    for(int i=0;i<192;i++)for(int j=0;j<i;j++)assert(group[i]!=group[j]);
    for(int id=2;id<int(stars.size());id++){
        Tuple v={0,1,id};
        if(decrease(v,3))continue;
        reps++;
        fill(covered,covered+2667,false);
        for(int i=0;i<3;i++)for(int t:families[v[i]].ids)
            for(int l:incidence[t])covered[l]=true;
        for(int i=0;i<3;i++){
            auto first=i?compose(flip,anchor[v[i]]):anchor[1];
            for(int j=0;j<3;j++)if(j!=i){
                auto g=compose(anchor[imageId(v[j],first)],first);
                assert(carries(g,stars[v[i]],stars[0]) && carries(g,stars[v[j]],stars[1]));
                for(auto& h:group)triple(v,compose(h,g));
            }
        }
        printf("checked %d prefixes\n",reps);fflush(stdout);
    }
    assert(reps==25);
    for(int i=1;i<=3;i+=2)for(int j=0;j<=i;j++)
        printf("fixed %d, fives %d: %d involutions, %lld nodes\n",i,j,cases[i][j],nodes[i][j]);
    puts("PASS");
}
