// Further check with conjugacy reduction inside the stabilizer of each triple.
#define TRIPLES_ONLY
#include "involution.cpp"
#include <set>
#include <string>
#include "last.inc"
int main(int argc,char** argv){
    alarm(4200);
    assert(argc==5);
    part=atoi(argv[1]);parts=atoi(argv[2]);
    firstLeaf=atoi(argv[3]);lastLeaf=atoi(argv[4]);
    assert(0<=part && part<parts && firstLeaf>=0 && lastLeaf>=firstLeaf);
    printf("part %d of %d, range [%d,%d)\n",part,parts,firstLeaf,lastLeaf);
    geometry();setup();
    assert(group.size()==192);
    for(int i=0;i<192;i++)for(int j=0;j<i;j++)assert(group[i]!=group[j]);
    int reps=0,seen=0,solved=0;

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
            if(fixed!=3 || fives!=3)continue;
            seen++;
            bool redundant=false;
            for(const auto& h:aut)if(done.count(compose(h,compose(g,inverse(h)))))redundant=true;
            if(redundant)continue;
            printf("triple %d, order %zu, case %d\n",reps,aut.size(),seen);fflush(stdout);
            lastCase(g,aut);
            done.insert(g);
            solved++;
        }
    }
    assert(reps==25 && seen==38 && solved==23);
    assert(raw==94208 && leaves==26712);
    if(parts==3 && firstLeaf==0 && lastLeaf>=leaves)assert(checked==8904);
    printf("DONE raw %d leaves %d checked %d nodes %lld worst %lld\n",raw,leaves,checked,visits,worst);
}
