#define main oldmain
#include "round1/check.cpp"
#undef main
// fixed q given on command line
using V=vector<U>;
U weight;
constexpr U unit=U(1)<<57;
template<bool up> inline U timesx(U v){return (Wide(v)*weight+(up?UINT64_MAX:0))>>64;}
struct Map{
    vector<pair<int,int>> arcs;
    void link(int i,int j){arcs.emplace_back(i,j);}
    template<bool rev> V run(const V &src,int n){
        V dst(n);
        for(auto [i,j]:arcs){
            if(rev)swap(i,j);
            dst[j]=add(dst[j],src[i]);
        }
        return dst;
    }
};
template<bool rev,bool up> void step(const Step &st,V &v){
    auto mulx=timesx<up>;
    auto one=[&](int a,int b,int size){
        for(int k=0;k<size;k++){
            U m=mulx(add(v[a+k],v[b+k]));
            v[a+k]=v[b+k]=m;
        }
    };
    int r=st.r;
    parallel(st.jobs.size(),[&](int i,int end){
        for(;i<end;i++){
            const auto& j=st.jobs[i];
            int h=j.h,m=D[r][h];
            if(h) one(j.close1,j.close2,D[r][h-1]);
            if(!m)continue;
            one(j.open1,j.open2,D[r][h+1]);
            U *a=v.data()+j.zero,*b=v.data()+j.openclose;
            if(!rev) for(int k=0;k<m;k++) b[k]=mulx(a[k]);
            auto join=[&](int src,int dst,int n){
                for(int k=0;k<n;k++){
                    if(rev)v[src+k]=mulx(a[dst+k]);
                    else {a[dst+k]=add(a[dst+k],mulx(v[src+k]));v[src+k]=0;}
                }
            };
            if(h)join(j.closeopen,0,m);
            for(int start:j.cc)join(start,0,m);
            for(auto f:st.blocks[h])join(j.oo+f.src,f.dst,f.len);
            if(rev)for(int k=0;k<m;k++){a[k]=add(a[k],mulx(b[k]));b[k]=0;}
        }
    });
}
// Each sweep transforms ordinary order into reversed order.
// rev computes its transpose.
struct Row{
    int w,n;
    vector<Step> first,last;
    Perm perm;
    Map enter,exit0,exit1,plug,late;
    Row(int w,int aux):w(w),n(w+2+aux),perm(reflection(n)){
        for(int k=1;k<=w;k++){
            if(k<=n-2-k)first.emplace_back(k,n);
            else last.emplace_back(n-2-k,n);
        }
        prefixes(n-1,n-1,[&](string s,int){
            int i=rankword(s,n-1);
            if(aux&&s.back()=='.')return;
            int idx=rankword(s.substr(0,1)+"."+s.substr(1),n);
            enter.link(i,idx);
            if(s[0]=='.')enter.link(i,rankword("()"+s.substr(1),n));
            else if(!aux)late.link(i,rankword("."+s,n));
            if(!aux)late.link(i,idx);
            exit0.link(rankword(flip(s.substr(0,w+1)+"."+s.substr(w+1)),n),i);
        });
        prefixes(n,n,[&](string s,int){
            if(s[w+1]=='.')return;
            int i=rankword(flip(s),n);
            if(aux){
                if(s.back()=='.')return;
                int a=mate(s,w+1),b=mate(s,w+2);
                if(a==w+2)return;
                s[min(a,b)]='(';s[max(a,b)]=')';
                exit1.link(i,rankword(s.substr(0,w+1),w+1));
            }else{
                exit1.link(i,rankword(s,n));
                if(s[0]=='.'){
                    s[0]='(';s[mate(s,w+1)]=')';
                }else{
                    int a=mate(s,0),b=mate(s,w+1);
                    if(a==w+1 && s.find_first_not_of('.',1)!=unsigned(w+1))return;
                    if(a!=w+1){s[a]='(';s[b]=')';}
                    s[0]='.';
                }
                plug.link(i,rankword(s.substr(0,w+1),w+1));
            }
        });
    }
    template<bool rev,bool up> void sweep(V& v,bool close=false){
        U finish=v[0]; 
        auto pass=[&](const vector<Step>& list){
            for(int j=0;j<int(list.size());j++){
                const Step& st=list[rev?list.size()-1-j:j];
                U val=close?timesx<up>(finish):0;
                step<rev,up>(st,v);
                if(close){U& t=v[rev?st.cycle:0];t=add(t,val);}
            }
        };
        pass(rev?last:first);
        V y(v.size());
        parallel(perm.size(),[&](int i,int end){for(;i<end;i++)y[i]=v[perm[i]];});
        v.swap(y);
        pass(rev?first:last);
    }
    template<bool up> V back(V v,bool end=false,bool right=false){
        V a=(right?plug:exit0).run<true>(v,perm.size());
        sweep<true,up>(a,end);
        V out=(end?late:enter).run<true>(a,D[n-1][0]); if(end)out[0]=v[0]; return out;
    }
    template<bool up> V forward(const V& v){
        V a=enter.run<false>(v,perm.size());
        sweep<false,up>(a);
        return a;
    }
};
struct Triple{
    int w;
    Row a;
    Triple(int w):w(w),a(w,0){}
    template<bool up> void compute(int K,int G){
        int n=D[w+1][0],m=D[w+2][0];
        V l(n),r(n);
        l[0]=r[0]=unit;
        V ll,rr;
        auto advance=[&](){
            l=a.exit0.run<false>(a.forward<up>(l),n);
            r=a.back<up>(std::move(r),true);
        };
        if(up){
            for(int j=0;j<=4*w+4;j++){
                if(j==2*w+2){ll=l;rr=r;}
                advance();
            }
            for(int i=0;i<n;i++){
               assert(l[i]>=ll[i]&&r[i]>=rr[i]);
               ll[i]=add(l[i],l[i]-ll[i]);rr[i]=add(r[i],r[i]-rr[i]);
            }
            for(int rep=0;;rep++){
                l=ll;r=rr;
                advance();
                int bad=0;
                for(int i=0;i<n;i++){
                    if(l[i]>ll[i]){ll[i]=l[i];bad++;}
                    if(r[i]>rr[i]){rr[i]=r[i];bad++;}
                }
                if(!bad){cerr<<"super iteration "<<rep<<endl;break;}
                assert(rep<500);
            }
        }
        for(int j=0;j<K;j++)advance();
        vector<V> top;
        top.push_back(a.back<up>(std::move(r),false,true));
        Wide z=0;
        for(int i=0;i<n;i++){Wide u=Wide(l[i])*top[0][i];if((z+=u)<u)abort();}
        if(z/unit>=UINT64_MAX)abort();
        cout<<w<<" 0 0 "<<up<<" "<<U(z/unit+(up&&z%unit!=0))<<endl;
        if(!G)return;
        Row b(w,1);
        for(int j=1;j<G;j++)top.push_back(a.back<up>(top.back()));
        l=a.exit1.run<false>(a.forward<up>(l),m);
        for(int i=1;i<=G;i++){
            V t=b.forward<up>(l);
            V v=b.exit1.run<false>(t,n);
            for(int j=1;j<=G;j++){
                Wide z=0;
                for(int k=0;k<n;k++){
                    Wide u=Wide(v[k])*top[j-1][k];
                    if((z+=u)<u)abort();
                }
                if(z/unit>=UINT64_MAX)abort();
                cout<<w<<" "<<i<<" "<<j<<" "<<up<<" "<<U(z/unit+(up&&z%unit!=0))<<"\n";
            }
            l=b.exit0.run<false>(t,m);
        }
        cout.flush();
    }
};
#ifndef LOCAL_TEST
int main(int argc,char **argv){
    assert(argc==7);init();int w=atoi(argv[1]),K=atoi(argv[2]),G=atoi(argv[3]);
    threads=atoi(argv[4]);weight=strtoull(argv[5],0,10);int mode=atoi(argv[6]);
    assert(w>=1&&w<=17&&K>=0&&G>=0&&G<=100&&threads>=1&&threads<=5);
    Triple t(w);
    if(mode!=2)t.compute<false>(K,G);
    if(mode!=1)t.compute<true>(K,G);
    return 0;
}
#endif
