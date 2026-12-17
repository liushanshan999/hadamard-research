#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
using Row=array<int,27>;
using Full=array<U,3>;
using P=array<int,13>;
constexpr U all=(1u<<27)-1;
int group,op[27][27],neg[27],off[13],idx[27];
vector<Row> Aut;
vector<P> Perm;
int tr(int a,int b,int c){
    if(group==1)return (a%9)+9*(b%3);
    return a%3+3*(b%3)+9*(c%3);
}
int sm(int x,int y){
    if(group==1)return tr(x+y,x/9+y/9,0);
    return tr(x+y,x/3%3+y/3%3,x/9+y/9);
}
int scale(int x,int k){
    int a=0;
    for(int i=0;i<k;++i)a=op[a][x];
    return a;
}
void prepare(){
    int i=0;
    for(int x=0;x<27;x++)for(int y=0;y<27;y++){
        op[x][y]=sm(x,y);
        if(!op[x][y])neg[x]=y;
    }
    for(int x=1;x<27;x++)if(x<neg[x]){
        off[i]=x;idx[x]=idx[neg[x]]=i++;
    }
    set<P> uniq;
    for(int a=0;a<27;a++)for(int b=0;b<27;b++)for(int c=0;c<(group==1?1:27);c++){
        if(scale(a,group==1?9:3)||scale(b,3)||scale(c,3))continue;
        Row r;
        set<int> seen;
        for(int x=0;x<27;x++){
            int y=group==1?op[scale(a,x%9)][scale(b,x/9)]:
                op[scale(a,x%3)][op[scale(b,x/3%3)][scale(c,x/9)]];
            r[x]=y;seen.insert(y);
        }
        if(seen.size()!=27)continue;
        Aut.push_back(r);
        P p;for(int j=0;j<13;j++)p[j]=idx[r[off[j]]];
        uniq.insert(p);
    }
    Perm.assign(uniq.begin(),uniq.end());
}
inline V code(const P& p){
    V r=0;
    for(auto x:p)r=(r<<4)|x;
    return r;
}
inline P decode(V a){
    P p;
    for(int j=12;j>=0;j--){p[j]=a&15;a>>=4;}
    return p;
}
P spectrum(U w){
    P v{};
    for(int i=0;i<27;i++)if((w>>i)&1)
        for(int j=0;j<i;j++)if((w>>j)&1)
            v[idx[op[i][neg[j]]]]++;
    return v;
}
template<class F> void subs(int k,int x,U w,F& f){
    if(!k){f(w);return;}
    for(int i=x;i<=27-k;i++)subs(k-1,i+1,w|(1u<<i),f);
}
using Pool=unordered_map<V,vector<U>>;
void build(int k,Pool& pool){
    // Use the centroid instead of a lexicographic orbit search when possible.
    auto add=[&](U w){
        if(k%3){
            int s=0;
            for(int i=1;i<27;i++)if((w>>i)&1)s=op[s][i];
            if(s)return;
        }
        V p=code(spectrum(w));
        if(k%3)pool[p].push_back(w);
        else pool.emplace(p,vector<U>{});
    };
    if(k%3)subs(k,0,0,add);
    else subs(k-1,1,1,add);
}
inline V transform(const P& p,const P& a){
    V z=0;
    for(int j=0;j<13;j++)z=(z<<4)|p[a[j]];
    return z;
}
vector<U> shifted(const vector<U>& rows){
    vector<U> out;
    for(U s:rows)for(int h=0;h<27;h++){
        U y=0;
        for(int i=0;i<27;i++)if((s>>i)&1)y|=1u<<op[i][h];
        out.push_back(y);
    }
    return out;
}
Full act(const Full& t,const Row& p){
    Full b{};
    for(int i=0;i<3;i++)for(int j=0;j<27;j++)if((t[i]>>j)&1)b[i]|=1u<<p[j];
    return b;
}
int pairsum(U s,int i){return ((s>>off[i])&1)+((s>>neg[off[i]])&1);}
inline bool ok(U a,U b,U c){return ((a&b&c)|(~(a|b|c)&all))==0;}
void verify(){
    Pool A,B,C,D;
    build(10,A);build(13,B);build(12,C);build(9,D);
    cout<<"spectra "<<A.size()<<" "<<B.size()<<" "<<C.size()<<" "<<D.size()<<endl;
    unordered_set<V> seen;
    vector<P> reps,ten;
    for(auto& e:B){
        if(seen.count(e.first))continue;
        P b=decode(e.first);
        reps.push_back(b);
        for(auto& p:Perm)seen.insert(transform(b,p));
    }
    assert(seen.size()==B.size());
    for(auto& e:A)ten.push_back(decode(e.first));
    set<Full> normalized,world;
    int accepted=0,distinct=0;
    for(auto b:reps){
        auto t=shifted(B.at(code(b)));
        for(auto a:ten){
            P f;
            bool bad=false;
            for(int i=0;i<13;i++){
                f[i]=18-2*a[i]-b[i];
                if(f[i]<0||f[i]>12){bad=true;break;}
            }
            if(bad||!C.count(code(f)))continue;
            ++accepted;
            auto avail=shifted(A.at(code(a)));
            for(auto x:avail)for(auto y:avail)for(auto z:t){
                U h=y^all;
                if((x&1)+(h&1)+(z&1)!=1)continue;
                bool match=true;
                for(int i=0;i<13;i++)if(pairsum(x,i)+pairsum(h,i)+pairsum(z,i)!=3){
                    match=false;break;
                }
                if(!match)continue;
                distinct++;
                Full u{x,h,z};
                if(world.count(u))continue;
                normalized.insert(u);
                for(auto& p:Aut)world.insert(act(u,p));
            }
        }
    }
    cout<<"representatives "<<reps.size()<<" PAF "<<accepted<<" fits "<<distinct
        <<" normalized "<<normalized.size()<<" total "<<world.size()<<endl;
    // Partition the second and third triples before testing all three columns.
    vector<Full> store[3];
    for(auto c:world)store[(c[1]&1)?0:((c[2]&1)?1:2)].push_back(c);
    V pairs=0,balanced=0,hit=0;
    for(auto a:normalized)for(auto b:world){
        int i=(a[0]&1)?0:((a[1]&1)?1:2),j=(b[1]&1)?0:((b[0]&1)?1:2);
        if(i==j)continue;
        pairs++;
        for(const auto& c:store[3-i-j]){
            if(!ok(a[1],b[0],c[2])||!ok(a[0],b[1],c[1])||!ok(a[2],b[2],c[0]))continue;
            balanced++;
            auto x=spectrum(a[0]^b[1]^c[1]);
            auto y=spectrum(a[1]^b[0]^c[2]);
            auto z=spectrum(a[2]^b[2]^c[0]);
            // Here the positive supports have sizes 10,14,18,9.
            P f;
            bool possible=true;
            for(int k=0;k<13;k++){
                f[k]=25-x[k]-y[k]-z[k];
                if(f[k]<0 || f[k]>9)possible=false;
            }
            if(possible&&D.count(code(f)))hit++;
        }
    }
    cout<<"pairs "<<pairs<<" balanced "<<balanced<<" hit "<<hit<<endl;
    assert(!hit);
}
int main(int argc,char** argv){
    assert(argc==2);group=atoi(argv[1]);assert(group==1||group==2);
    prepare();verify();
}
