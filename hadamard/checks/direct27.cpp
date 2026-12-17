#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <unordered_map>
#include <vector>
#include <fstream>
#include <intrin.h>
using namespace std;
using U=uint32_t;
using H=uint64_t;
using S=array<int,13>;
constexpr U full=(1u<<27)-1;
int table[27][27],inv[27],lag[13];
U side[27][3][512];
vector<array<int,27>> aut;
inline int pc(U a){return int(__popcnt(a));}
inline int first(U a){ unsigned long i=0; _BitScanForward(&i,a); return int(i); }
inline U moveby(U a,int t){
    return side[t][0][a&511] | side[t][1][(a>>9)&511] | side[t][2][a>>18];
}
inline U trans(U a,const array<int,27>& p){
    U b=0;
    while(a){ int i=first(a); b|=1u<<p[i]; a&=a-1; }
    return b;
}
inline int add(int x,int y){return table[x][y];}
int times(int a,int x){
    int r=0;
    while(a--)r=add(x,r);
    return r;
}
inline U canon(U a){
    U m=a;
    U left=a;
    while(left){
        int x=first(left); left&=left-1;
        U b=moveby(a,inv[x]);
        if(b<m)m=b;
    }
    return m;
}
inline U reflect(U a){
    U b=0;
    while(a){int i=first(a);a&=a-1;b|=1u<<inv[i];}
    return b;
}
void init(int group){
    int d=group==0?27:group==1?9:3;
    for(int x=0;x<27;x++)for(int y=0;y<27;y++){
        int a=(x%d+y%d)%d;
        if(group==1)a+=9*((x/9+y/9)%3);
        if(group==2)a+=3*((x/3%3+y/3%3)%3)+9*((x/9+y/9)%3);
        table[x][y]=a;
        if(!a)inv[x]=y;
    }
    int p=0;
    for(int t=0;t<27;t++){
        if(t<inv[t])lag[p++]=t;
        for(int j=0;j<3;j++)for(int x=1;x<512;x++)
            side[t][j][x]=side[t][j][x&(x-1)] | (1u<<add(t,j*9+first(x)));
    }
    assert(p==13);
    for(int u=1;u<27;u++)for(int v=0;v<(group?27:1);v++)for(int w=0;w<(group>1?27:1);w++){
        if(times(d,u)||times(3,v)||times(3,w))continue;
        U m=0;
        array<int,27> a;
        for(int i=0;i<27;i++){
            int x=times(i%d,u),y=times(i/d%3,v),z=times(i/(d*3),w);
            a[i]=add(add(x,y),z);
            m|=1u<<a[i];
        }
        if(m==full)aut.push_back(a);
    }
    cout<<"automorphisms "<<aut.size()<<endl;
}
using Perm=array<int,27>;
vector<array<int,13>> autlag;
void autindex(){
    for(auto& a:aut){
        array<int,13> x;
        for(int j=0;j<13;j++){
            int b=a[lag[j]];b=min(b,inv[b]);
            x[j]=int(find(lag,lag+13,b)-lag);
            assert(x[j]!=13);
        }
        autlag.push_back(x);
    }
    sort(autlag.begin(),autlag.end());
    autlag.erase(unique(autlag.begin(),autlag.end()),autlag.end());
}
inline S counts(U x){
    S r;
    for(int i=0;i<13;i++)r[i]=pc(x&moveby(x,lag[i]));
    return r;
}
inline H pack(const S& v){
    H a=0;
    for(int i=0;i<13;i++)a|=H(v[i])<<(4*i);
    return a;
}
inline U next(U v){
    U c=v&-v, r=v+c;
    return (((r^v)>>2)/c)|r;
}
using Pool=vector<pair<H,U>>;
Pool indexof(int k){
    Pool out;
    for(U x=(1u<<k)-1;x<=full;x=::next(x)){
        if(!(x&1) || canon(x)!=x || canon(reflect(x))<x)continue;
        out.emplace_back(pack(counts(x)),x);
    }
    sort(out.begin(),out.end());
    return out;
}
template<class F> void each(const Pool& p,H key,F f){
    auto it=lower_bound(p.begin(),p.end(),make_pair(key,0u));
    while(it!=p.end() && it->first==key){
        f(it->second);
        ++it;
    }
}
vector<U> symreps(){
    set<U> seen;
    vector<U> out;
    for(U m=0;m<8192;m++){
        U a=1;
        for(int i=0;i<13;i++)a|=1u<<(m>>i&1?lag[i]:inv[lag[i]]);
        if(seen.count(a))continue;
        out.push_back(a);
        for(auto& s:aut)seen.insert(trans(a,s));
    }
    assert(seen.size()==8192);
    return out;
}
vector<U> copies(U x){
    set<U> v;
    for(int t=0;t<27;t++)for(U u:{x,reflect(x)})v.insert(moveby(u,t));
    return vector<U>(v.begin(),v.end());
}
H hcanon(H k){
    H a=k;
    for(auto& p:autlag){
        H b=0;
        for(int i=0;i<13;i++)b|=((k>>(4*p[i]))&15)<<(4*i);
        a=min(a,b);
    }
    return a;
}
using Triple=array<H,3>;
inline H spread(H a){
    H v=0;
    for(int i=0;i<12;i++)v|=((a>>(4*i))&15)<<(5*i);
    return v;
}
vector<Triple> equal_paf(const Pool& T,const Pool& F,const Pool& Q){
    autindex();
    vector<H> ten;
    for(auto& t:T)if(ten.empty()||t.first!=ten.back()){
        ten.push_back(t.first);
    }
    vector<H> qs;
    H last=0;
    for(auto& p:Q)if(p.first!=last){
        last=p.first;
        if(hcanon(last)==last)qs.push_back(last);
    }
    unordered_set<H> f;
    for(auto& p:F)f.insert(p.first);
    cout<<"unique PAF "<<ten.size()<<" "<<qs.size()<<" "<<f.size()<<endl;
    H mask=0;
    for(int i=0;i<12;i++)mask|=H(1)<<(5*i);
    vector<H> expanded;
    for(auto x:ten)expanded.push_back(2*spread(x));
    vector<U> bitmap(1<<19);
    auto idx=[](H a){return U((a*0x9e3779b97f4a7c15ULL)>>40);};
    for(auto z:f){
        U b=idx(spread(z));bitmap[b>>5]|=1u<<(b&31);
    }
    vector<Triple> solutions;
    for(H y:qs){
        H t=18*mask-spread(y);
        for(int ix=0;ix<int(ten.size());ix++){
            H w=t-expanded[ix];
            if(w&(16*mask))continue;
            U b=idx(w);
            if(!(bitmap[b>>5]>>(b&31)&1))continue;
            H x=ten[ix];
            H a=0;
            for(int i=0;i<13;i++){
                int j=18-int(y>>(4*i)&15)-2*int(x>>(4*i)&15);
                if(j<0||j>12){a=0;break;}
                a|=H(j)<<(4*i);
            }
            if(a && f.count(a))solutions.push_back({x,y,a});
        }
    }
    return solutions;
}
struct Candidate{
    U a,b,c;
    H f;
    bool operator<(const Candidate& r)const{
        return tie(a,b,c,f)<tie(r.a,r.b,r.c,r.f);
    }
};
vector<Candidate> search_same(const Pool& T,const Pool& F,const Pool& Q){
    auto sol=equal_paf(T,F,Q);
    vector<Candidate> result;
    long long fits=0,skew=0,distinct=0;
    for(auto [x,y,f]:sol){
        for(int i=0;i<13;i++)assert(2*((x>>(4*i))&15)+((y>>(4*i))&15)+((f>>(4*i))&15)==18);
        vector<U> pos,neg,other;
        each(T,x,[&](U m){
            for(U a:copies(m)){
                pos.push_back(a);
                neg.push_back(a^full);
            }
        });
        each(Q,y,[&](U m){
            for(U a:copies(m))other.push_back(a);
        });
        unordered_map<U,vector<U>> parity;
        for(U c:other)parity[c^reflect(c)].push_back(c);
        for(U a:pos)for(U b:neg){
            if((a&1)+(b&1)>1)continue;
            U x1=reflect(a),x2=reflect(b);
            auto iter=parity.find(a^x1^b^x2^full^1u);
            if(iter==parity.end())continue;
            for(U c:iter->second){
                if((a&1)+(b&1)+(c&1)!=1)continue;
                U y1=reflect(c);
                U bit0=a^x1^b^x2^c^y1;
                if(bit0!=(full^1u))continue;
                bool ok=true;
                for(int j=0;j<13;j++){
                    U h=(1u<<lag[j])|(1u<<inv[lag[j]]);
                    if(pc(a&h)+pc(b&h)+pc(c&h)!=3){ok=false;break;}
                }
                if(!ok)continue;
                result.push_back({a,b,c,f});
                ++fits;
                if(c==(reflect(c)^full^1))skew++;
                if(a!=(b^full))distinct++;
                if(fits<6)cout<<"example "<<a<<" "<<b<<" "<<c<<" "<<f<<endl;
            }
        }
    }
    cout<<"same "<<sol.size()<<" fits "<<fits<<" skew "<<skew<<" distinct "<<distinct<<endl;
    return result;
}
Candidate image(Candidate a,const Perm& p){
    auto b=Candidate{trans(a.a,p),trans(a.b,p),trans(a.c,p),0};
    auto x=counts(b.a),u=counts(b.c);
    S c;
    for(int i=0;i<13;i++)c[i]=18-2*x[i]-u[i];
    b.f=pack(c);
    return b;
}
inline bool balanced(U a,U b,U c){
    return ((a&b&c)|(~(a|b|c)&full))==0;
}
inline int origin(Candidate c,int n){
    return n==1 ? ((c.a&1)?0:(c.b&1)?1:2)
        : n==2 ? ((c.a&1)?1:(c.b&1)?0:2)
        : ((c.a&1)?2:(c.b&1)?0:1);
}
void joint(const vector<Candidate>& base, const Pool& F,const Pool& G,int level){
    set<Candidate> normalized,rows;
    for(auto a:base){
        if(rows.count(a))continue;
        normalized.insert(a);
        for(auto& p:aut)rows.insert(image(a,p));
    }
    vector<Candidate> store[3];
    for(auto& p:rows)store[origin(p,3)].push_back(p);
    cout<<"normalized "<<normalized.size()<<" all "<<rows.size()<<" third "<<store[0].size()<<" "<<store[1].size()<<" "<<store[2].size()<<endl;
    if(level==-1){
        ofstream file("tmp/direct27-cache.bin",ios::binary);
        for(const auto* pool:{&normalized,&rows}){
            int n=int(pool->size());
            file.write((const char*)&n,sizeof(n));
            for(auto row:*pool)file.write((const char*)&row,sizeof(row));
            int freq[3][4]={};
            for(auto row:*pool){
                int k=origin(row,1);
                int t=row.a==(row.b^full)?0:
                    row.a==(reflect(row.b)^full)?1:
                    row.c==(reflect(row.c)^full^1)?2:3;
                freq[k][t]++;
            }
            for(auto& a:freq){
                for(auto i:a)cout<<i<<" ";
                cout<<endl;
            }
        }
        assert(file.good());
        return;
    }
    if(level==0)return;
    unsigned long long n=0,t=0,q=0;
    for(auto a:normalized){
        for(auto b:rows){
            int left=origin(a,1),right=origin(b,2);
            if(left==right)continue;
            const auto& pool=store[3-left-right];
            ++n;
            for(const auto& c:pool){
                if(!balanced(a.a,b.b,c.b)||!balanced(a.b,b.a,c.c)||!balanced(a.c,b.c,c.a))continue;
                ++t;
                U x=a.a^b.b^c.b, y=a.b^b.a^c.c, z=a.c^b.c^c.a;
                assert(pc(x)==10&&pc(y)==14&&pc(z)==18);
                auto p=counts(x),r=counts(y^full),s=counts(z^full);
                S rem;
                for(int i=0;i<13;i++)rem[i]=15-p[i]-r[i]-s[i];
                if(*min_element(rem.begin(),rem.end())<0)continue;
                each(G,pack(rem),[&](U g){
                    ++q;
                    if(q<=2)cout<<"nine "<<x<<" "<<y<<" "<<z<<" "<<g<<endl;
                });
            }
        }
    }
    cout<<"pairs "<<n<<" balanced "<<t<<" nine "<<q<<endl;
}
int main(int argc,char** argv){
    assert(argc>=2);
    init(atoi(argv[1]));
    auto P=symreps();
    auto T=indexof(10),F=indexof(12),G=indexof(9);
    if(argc>2){
        auto fits=search_same(T,F,indexof(13));
        joint(fits,F,G,argc>3?atoi(argv[3]):0);
        return 0;
    }
    cout<<"skew reps "<<P.size()<<" X orbits "<<T.size()<<" F orbits "<<F.size()<<" G orbits "<<G.size()<<endl;
    map<H, vector<pair<U,U>>> good;
    for(auto& r:P){
        S c=counts(r);
        for(auto& t:T){
            H e=0;
            for(int i=0;i<13;i++){
                int j=19-c[i]-2*int(t.first>>(4*i)&15);
                if(j<0||j>12){e=0;break;}
                e|=H(j)<<(4*i);
            }
            if(!e)continue;
            each(F,e,[&](U f){good[e].emplace_back(t.second,r);});
        }
    }
    size_t base=0;for(auto& x:good)base+=x.second.size();
    cout<<"F spectra "<<good.size()<<" base "<<base<<endl;
    size_t rows=0;
    for(auto& y:good){
        for(auto& zr:y.second){
            for(U z:copies(zr.first))if(!(z&1)){
                S b;
                for(int i=0;i<13;i++){
                    int a=lag[i];
                    b[i]=int(y.first>>(4*i)&15)-3-((z>>a)&1)-((z>>inv[a])&1);
                }
                if(*min_element(b.begin(),b.end())<0)continue;
                each(G,pack(b),[&](U g){
                    rows++;
                    if(rows<11)cout<<"base "<<z<<" "<<zr.second<<" "<<g<<" "<<y.first<<endl;
                });
            }
        }
    }
    cout<<"completions "<<rows<<endl;
    return 0;
}
