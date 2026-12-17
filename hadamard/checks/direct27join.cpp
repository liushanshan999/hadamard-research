#define main direct27_base
#include "direct27.cpp"
#undef main
#include <atomic>
#include <chrono>
#include <mutex>
#include <thread>

using Row=array<U,3>;
struct Totals {
    H pairs=0,scans=0,balanced=0,nine=0,complete=0;
    void merge(Totals c){
        pairs+=c.pairs;scans+=c.scans;balanced+=c.balanced;nine+=c.nine;complete+=c.complete;
    }
};
struct Stage {
    Row w;
    H f;
    int orig;
    array<int,13> codes;
};
int ternary[8192],rev[8192];
inline bool skew(Candidate c){return (c.c^reflect(c.c))==(full^1);}
inline int word(Row x,int h){
    int m=0;
    for(int i=0;i<3;i++)m|=((x[i]>>h&1)<<(2*i))|((x[i]>>(27-h)&1)<<(2*i+1));
    return m;
}
int ordercols[][3]={{1,2,0},{0,2,1},{0,1,2}};
Stage stage(Candidate c,int id,int pivot){
    Row x=id==0?Row{c.a,c.b,c.c}:id==1?Row{c.b,c.a,c.c}:Row{c.b,c.c,c.a};
    Stage t{};
    for(int i=0;i<3;i++)t.w[i]=x[ordercols[pivot][i]];
    t.f=c.f;
    t.orig=(t.w[0]&1)?0:(t.w[1]&1)?1:2;
    for(int i=0;i<13;i++)t.codes[i]=word(t.w,i+1);
    return t;
}
using Bits=vector<H>;
constexpr int TS=1594323;
struct Interval{U lo,hi;};
vector<Interval> keys;
vector<U> refs;
struct Fast{
    vector<Row> sets;
    vector<Interval> ids;
};
Fast fast[3];
void make_fast(const vector<Candidate>& world){
    map<U,vector<Candidate>> bucket[3];
    map<U,int> maps;
    for(auto c:world)if(skew(c)){
        U m=c.c>>1&8191;
        bucket[origin(c,3)][m].push_back(c);
        maps[m]=0;
    }
    int i=0;
    keys.resize(TS);
    for(auto& x:maps){
        x.second=i++;
        for(int o:{0,2}){
            auto& p=fast[o];
            auto& v=bucket[o][x.first];
            U k=U(p.sets.size());
            for(auto c:v)p.sets.push_back({c.b,c.c,c.a});
            p.ids.push_back({k,U(p.sets.size())});
        }
        for(int sub=0;sub<8192;sub++){
            auto idx=ternary[sub&x.first]+2*ternary[sub&~x.first];
            keys[idx].hi++;
        }
    }
    U n=0;
    for(auto& r:keys){
        U cnt=r.hi;
        r.lo=r.hi=n;
        n+=cnt;
    }
    refs.resize(n);
    for(auto x:maps)for(int sub=0;sub<8192;sub++){
        auto idx=ternary[sub&x.first]+2*ternary[sub&~x.first];
        refs[keys[idx].hi++]=x.second;
    }
    cout<<"skew lists "<<maps.size()<<" partial "<<refs.size()<<endl;
}
struct Masks{
    vector<Row> sets;
    int span=0;
    vector<H> bits;
    const H* ptr[13][64][64]{};
    void make(const vector<Candidate>& world,int o){
        for(auto c:world)if(!skew(c)&&origin(c,3)==o)sets.push_back({c.b,c.c,c.a});
        if(sets.empty())return;
        span=(int(sets.size())+63)/64;
        bits.resize(13*141*span);
        int z=0;
        for(int i=0;i<13;i++){
            map<pair<int,int>,H*> options;
            for(int a=0;a<64;a++)if(pc(a)==3)for(int b=0;b<64;b++)if(pc(b)==3){
                pair<int,int> key{a&b,(~(a|b))&63};
                H*& p=options[key];
                if(!p){
                    p=&bits[z];
                    z+=span;
                    for(int t=0;t<int(sets.size());t++){
                        int w=word(sets[t],i+1);
                        if(!(w&key.first)&&!(~w&key.second))p[t>>6]|=1ULL<<(t&63);
                    }
                }
                ptr[i][a][b]=p;
            }
            assert(options.size()==141);
        }
    }
};
Masks masks[3];
mutex output;
atomic<int> reported{0};
unordered_map<H,vector<U>> twelve,nine;
inline H fourth(Row t){
    S p=counts(t[0]),q=counts(t[1]),r=counts(t[2]),x;
    for(int i=0;i<13;i++)x[i]=25-p[i]-q[i]-r[i];
    return pack(x);
}
void finish(Row x,Row y,Row z,Row t,H g,int pivot,Totals& n){
    auto a=twelve.at(fourth(x)),b=twelve.at(fourth(y)),c=twelve.at(fourth(z));
    vector<U> d;
    for(U u:nine.at(g))for(U v:copies(u))d.push_back(v^full);
    unordered_set<U> target(d.begin(),d.end());
    int good=0;
    for(U p:a)for(U q:b)for(U r:c){
        if(!balanced(p,q,r)||!target.count(p^q^r))continue;
        good++;
        if(reported.fetch_add(1)!=0)continue;
        lock_guard<mutex> lock(output);
        cout<<"COMPLETE pivot "<<pivot;
        for(Row a:{x,y,z,t})for(U u:a)cout<<" "<<u;
        cout<<" fourths "<<p<<" "<<q<<" "<<r<<" "<<(p^q^r)<<endl;
    }
    n.complete+=good;
}
inline void accept(Row x,Row y,Row z,int pivot,Totals& n){
    n.balanced++;
    Row t;
    for(int j=0;j<3;j++)t[ordercols[pivot][j]]=x[j]^y[j]^z[j];
    assert(pc(t[0])==10&&pc(t[1])==14&&pc(t[2])==18);
    auto a=counts(t[0]),b=counts(t[1]^full),c=counts(t[2]^full);
    S f;
    for(int i=0;i<13;i++){
        f[i]=15-a[i]-b[i]-c[i];
        if(f[i]<0||f[i]>9)return;
    }
    H key=pack(f);
    if(nine.count(key)){
        n.nine++;
        finish(x,y,z,t,key,pivot,n);
    }
}
inline void fasts(const Stage& l,const Stage& r,int pivot,Totals& n){
    int o=3-l.orig-r.orig;
    auto x=l.w,y=r.w;
    U a=x[1]&y[1],b=~(x[1]|y[1])&full;
    U one=(b>>1&8191)|rev[a>>14],zero=(a>>1&8191)|rev[b>>14];
    if(one&zero)return;
    auto key=keys[ternary[one]+2*ternary[zero]];
    auto& c=fast[o];
    U u=x[0]&y[0],v=~(x[0]|y[0])&full,p=x[2]&y[2],q=~(x[2]|y[2])&full;
    for(U j=key.lo;j<key.hi;j++){
        auto part=c.ids[refs[j]];
        n.scans+=part.hi-part.lo;
        for(U k=part.lo;k<part.hi;k++){
            auto z=c.sets[k];
            if((z[0]&u)|(~z[0]&v)|(z[2]&p)|(~z[2]&q))continue;
            assert(balanced(x[1],y[1],z[1]));
            accept(x,y,z,pivot,n);
        }
    }
}
inline void slow(const Stage& l,const Stage& r,Totals& n){
    auto& c=masks[3-l.orig-r.orig];
    if(c.span==0)return;
    const H* p[13];
    for(int i=0;i<13;i++)p[i]=c.ptr[i][l.codes[i]][r.codes[i]];
    for(int j=0;j<c.span;j++){
        H t=p[0][j]&p[1][j]&p[2][j]&p[3][j]&p[4][j]&p[5][j]&p[6][j]&p[7][j]&p[8][j]&p[9][j]&p[10][j]&p[11][j]&p[12][j];
        while(t){
            unsigned long k;_BitScanForward64(&k,t);t&=t-1;
            auto z=c.sets[j*64+k];
            for(int a=0;a<3;a++)assert(balanced(l.w[a],r.w[a],z[a]));
            accept(l.w,r.w,z,2,n);
        }
    }
}
vector<Candidate> load(ifstream& in){
    int n=0;
    in.read((char*)&n,4);
    vector<Candidate> v(n);
    in.read((char*)v.data(),sizeof(Candidate)*n);
    assert(in.good());
    return v;
}
void pass(int id,const vector<Candidate>& norm,const vector<Candidate>& world,int threads,int cap,Totals& total){
    // Partition by the last skew row, or use the all-nonskew case.
    int pivot=id<0?2:id;
    int left=pivot==2?0:2,right=3-pivot-left;
    vector<Stage> l,r[3];
    for(auto a:norm)if(left<id||!skew(a))l.push_back(stage(a,left,pivot));
    for(auto a:world)if(right<id||!skew(a)){
        auto v=stage(a,right,pivot);
        r[v.orig].push_back(v);
    }
    if(cap&&int(l.size())>cap)l.resize(cap);
    atomic<int> iter{0};
    vector<thread> workers;
    Totals all;
    auto start=chrono::steady_clock::now();
    for(int j=0;j<threads;j++)workers.emplace_back([&]{
        Totals n;
        while(true){
            int i=iter.fetch_add(1);
            if(i>=int(l.size()))break;
            auto& a=l[i];
            for(int o=0;o<3;o++)if(o!=a.orig){
                if(id>=0 && 3-a.orig-o==1)continue;
                n.pairs+=r[o].size();
                if(id>=0)for(auto& b:r[o])fasts(a,b,pivot,n);
                else for(auto& b:r[o])slow(a,b,n);
            }
        }
        lock_guard<mutex> lock(output);
        all.merge(n);
    });
    for(auto& th:workers)th.join();
    cout<<"pass "<<id<<" left "<<l.size()<<" pairs "<<all.pairs<<" scans "<<all.scans
        <<" balanced "<<all.balanced<<" nine "<<all.nine<<" completed "<<all.complete
        <<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    total.merge(all);
}
int main(int argc,char** argv){
    int group=argc>1?atoi(argv[1]):0;
    assert(group==0);
    init(group);
    int threads=argc>2?atoi(argv[2]):4,cap=argc>3?atoi(argv[3]):0;
    for(int j=1;j<8192;j++){
        ternary[j]=3*ternary[j>>1]+(j&1);
        rev[j]=(rev[j>>1]>>1)|((j&1)<<12);
    }
    ifstream file("tmp/direct27-cache.bin",ios::binary);
    auto norm=load(file),world=load(file);
    assert(norm.size()*aut.size()==world.size());
    for(auto a:world)assert(fourth({a.a,a.b,a.c})==a.f);
    for(auto p:indexof(9))nine[p.first].push_back(p.second);
    unordered_set<H> need;
    for(auto a:world)need.insert(a.f);
    for(auto p:indexof(12))if(need.count(p.first))for(U v:copies(p.second))twelve[p.first].push_back(v);
    cout<<"world "<<world.size()<<" nine "<<nine.size()<<" twelve "<<twelve.size()<<endl;
    make_fast(world);
    Totals result;
    for(int id=2;id>=0;id--)pass(id,norm,world,threads,cap,result);
    for(int o=0;o<3;o++)masks[o].make(world,o);
    pass(-1,norm,world,threads,cap,result);
    cout<<"balanced "<<result.balanced<<" nine "<<result.nine<<" completed "<<result.complete<<endl;
}
