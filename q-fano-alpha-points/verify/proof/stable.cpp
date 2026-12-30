// Further check with conjugacy reduction inside the stabilizer of each triple.
#define TRIPLES_ONLY
#include "involution.cpp"
#include <set>
#include <string>
int main(int argc,char** argv){
    alarm(4200);
    assert(argc==2);
    string mode=argv[1];
    assert(mode=="moved" || mode=="two" || mode=="three");
    geometry();setup();
    assert(group.size()==192);
    for(int i=0;i<192;i++)for(int j=0;j<i;j++)assert(group[i]!=group[j]);
    int reps=0,seen=0,solved=0;
    long long total=0;
    for(int id=2;id<int(stars.size());id++){
        Tuple v={0,1,id};
        if(decrease(v,3))continue;
        reps++;
        fill(covered,covered+2667,false);
        for(int i=0;i<3;i++)for(int t:families[v[i]].ids)
            for(int l:incidence[t])covered[l]=true;
        vector<Matrix> aut;
        for(int i=0;i<3;i++){
            auto first=i?compose(flip,anchor[v[i]]):anchor[1];
            for(int j=0;j<3;j++)if(j!=i){
                auto g=compose(anchor[imageId(v[j],first)],first);
                assert(carries(g,stars[v[i]],stars[0]) && carries(g,stars[v[j]],stars[1]));
                for(auto& h:group){
                    Matrix a=compose(h,g);
                    if(carries(a,stars[v[3-i-j]],stars[id]))aut.push_back(a);
                }
            }
        }
        set<Matrix> done;
        for(const auto& g:aut){
            bool invol=true;
            int size=0;
            for(int x=0;x<128;x++){
                if(g[g[x]]!=x)invol=false;
                size+=g[x]==x;
            }
            if(!invol || size!=16)continue;
            int fixed=0,fives=0;
            for(int i=0;i<3;i++)if(carries(g,stars[v[i]],stars[v[i]])){
                fixed++;
                int m=0;
                for(int t:families[v[i]].ids){
                    const auto& p=planes[t];
                    if(planeId[g[p[0]]][g[p[1]]][g[p[3]]]==t)m++;
                }
                assert(m==5 || m==7);
                fives+=m==5;
            }
            if(mode=="moved" && !(fixed==1 && fives==1))continue;
            if(mode=="two" && !(fixed==3 && fives==2))continue;
            if(mode=="three" && !(fixed==3 && fives==3))continue;
            seen++;
            bool redundant=false;
            for(const auto& h:aut)if(done.count(compose(h,compose(g,inverse(h)))))redundant=true;
            if(redundant)continue;
            printf("triple %d, order %zu, case %d\n",reps,aut.size(),seen);fflush(stdout);
            cover.init(g);
            if(cover.solve(0,cover.L)){
                printf("UNRESOLVED\n");return 1;
            }
            done.insert(g);
            solved++;total+=cover.nodes;
            printf("excluded with %lld nodes, cumulative %lld\n",cover.nodes,total);fflush(stdout);
        }
    }
    assert(reps==25);
    printf("involutions %d, conjugacy representatives %d, nodes %lld\n",seen,solved,total);
    puts("PASS");
}

