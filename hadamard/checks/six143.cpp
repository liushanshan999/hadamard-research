// Enumerate 11-fiber sums on C6 x C13 under reflection on C6 alone.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <future>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using Row = array<int,5>;
using Profile = array<int,4>;
using Sig = array<int,8>;
struct Item { int cost; Row v; };
map<int,vector<Item>> rows;
int labels[13]={};
const int coeff[4][4]={{1,2,2,1},{1,1,-1,-1},{1,-1,-1,1},{1,-2,2,-1}};
const int bound[4]={863,797,797,797};
const int signs[6]={-11,-9,-1,1,9,11};

void cells(){
    for(int i=0;i<4;++i) for(int j:{1,3,9}) labels[((1<<i)*j)%13]=i+1;
    for(int i=1;i<13;++i) assert(labels[i]>0);
    for(int a:signs) for(int b:signs) for(int c:signs) for(int d:signs) for(int e:signs){
        int s=a+3*(b+c+d+e);
        if(abs(s)>23) continue;
        int cost=(a*a+3*(b*b+c*c+d*d+e*e)-13)/40;
        rows[s].push_back({cost,{a,b,c,d,e}});
    }
    for(auto& p:rows) sort(p.second.begin(),p.second.end(),[](auto& a,auto& b){
        return a.cost<b.cost;
    });
}

bool channel(const Row& a, const Row& b, const Row& c, const Row& d, int k, Sig& sig) {
    int v[5];
    for(int j=0;j<5;++j) v[j]=(a[j]+coeff[k][1]*b[j]+coeff[k][2]*c[j]+coeff[k][3]*d[j])/2;
    int e=v[0]*v[0]+3*(v[1]*v[1]+v[2]*v[2]+v[3]*v[3]+v[4]*v[4]);
    if(e>bound[k])return false;
    int x=0,y=0;
    for(int i=0;i<13;++i){
        x+=v[labels[i]]*v[labels[(i+1)%13]];
        y+=v[labels[i]]*v[labels[(i+2)%13]];
    }
    int l=2*(863-e)+x+y;
    if(l<0 || l*l<13*(x-y)*(x-y))return false;
    sig[2*k]=e;
    sig[2*k+1]=x-y;
    return true;
}

using U = uint64_t;
using Projection = array<unsigned short,4>;
struct Raw {
    Sig key;
    Projection lift;
    bool operator<(const Raw& b) const {return key!=b.key?key<b.key:lift<b.lift;}
};
struct Entry {
    Sig key;
    unsigned begin,end;
    bool operator<(const Entry& b) const {return key<b.key;}
    bool operator==(const Entry& b) const {return key==b.key;}
};

vector<Projection> fibres;
// D=E+10B, where E is a sign, B=0,+1,-1. C=+1 or -1 when B=0.
unsigned short project(const Row& r) {
    int u=0,free3=0,free1=0;
    for(int j=0;j<5;++j){
        int b=(r[j]>1)-(r[j]<-1);
        int e=r[j]-10*b;
        assert(abs(e)==1);
        u+=(j?3:1)*(e-b);
        if(!b){
            if(j)++free3;
            else free1=1;
        }
    }
    return (u+26)*16+2*free3+free1;
}
vector<int> possibleC(unsigned short p) {
    int a=(p%16)/2;
    vector<int> out;
    for(int k=-a;k<=a;k+=2)for(int t=-(p%2);t<=int(p%2);t+=2)out.push_back(3*k+t);
    return out;
}

vector<U> energies(const Entry& entry) {
    vector<U> out;
    for(unsigned pos=entry.begin;pos<entry.end;++pos){
        auto p=fibres.at(pos);
        int u[4]={};
        for(int k=0;k<4;++k)for(int i=0;i<4;++i)u[k]+=coeff[k][i]*(p[i]/16-26);
        auto a=possibleC(p[0]),b=possibleC(p[1]),c=possibleC(p[2]),d=possibleC(p[3]);
        for(int x:a)for(int y:b)for(int z:c)for(int w:d){
            U key=0;
            for(int k=0;k<4;++k){
                int v=x+coeff[k][1]*y+coeff[k][2]*z+coeff[k][3]*w;
                int e=u[k]*u[k]+11*v*v;
                if(e>3452)break;
                key+=U(e)<<(16*k);
                if(k==3)out.push_back(key);
            }
        }
    }
    sort(out.begin(),out.end());
    out.erase(unique(out.begin(),out.end()),out.end());
    return out;
}
bool compatible(const array<Entry,4>& w){
    array<vector<U>,4> v;
    for(int j=0;j<4;++j){
        v[j]=energies(w[j]);
        if(v[j].empty())return false;
    }
    sort(v.begin(),v.end(),[](auto& a,auto& b){return a.size()<b.size();});
    if(v[0].size()*v[3].size()>v[1].size()*v[2].size()){
        swap(v[0],v[1]);
        swap(v[2],v[3]);
    }
    unordered_set<U> seen;
    for(auto a:v[0])for(auto b:v[3])seen.insert(a+b);
    const U need=3452ULL*0x0001000100010001ULL;
    for(auto a:v[1])for(auto b:v[2])if(seen.count(need-a-b))return true;
    return false;
}

using Table = map<int,vector<Entry>>;
using Terms = vector<pair<const vector<Entry>*,const vector<Entry>*>>;
Table enumerate(Profile r,int limit){
    auto& A=rows[r[0]]; auto& B=rows[r[1]]; auto& C=rows[r[2]]; auto& D=rows[r[3]];
    Table output;
    map<int,vector<Raw>> groups;
    int64_t count=0,valid=0;
    for(int i=0;i<int(A.size());++i){
        auto& a=A[i];
        for(int j=0;j<int(B.size());++j){
            auto& b=B[j];
            int h=a.cost+2*b.cost;
            if(h>limit)break;
            for(int k=0;k<int(C.size());++k){
                auto& c=C[k];
                int g=h+2*c.cost;
                if(g>limit)break;
                for(int t=0;t<int(D.size());++t){
                    auto& d=D[t];
                    int u=g+d.cost;
                    if(u>limit)break;
                    ++count;
                    Sig v;
                    if(channel(a.v,b.v,c.v,d.v,0,v) && channel(a.v,b.v,c.v,d.v,3,v)
                        && channel(a.v,b.v,c.v,d.v,1,v) && channel(a.v,b.v,c.v,d.v,2,v)){
                        ++valid;
                        groups[u].push_back({v,{project(a.v),project(b.v),project(c.v),project(d.v)}});
                    }
                }
            }
        }
    }
    cout<<count<<" "<<valid;
    for(auto& p:groups){
        auto& v=p.second;
        auto& dst=output[p.first];
        sort(v.begin(),v.end());
        for(auto& item:v){
            if(dst.empty() || dst.back().key!=item.key){
                unsigned off=unsigned(fibres.size());
                dst.push_back({item.key,off,off});
            }else if(fibres.back()==item.lift)continue;
            fibres.push_back(item.lift);
            ++dst.back().end;
        }
        cout<<" "<<p.first<<" "<<dst.size();
    }
    cout<<endl;
    return output;
}

// The linear fingerprint only locates possible matches. Compare all 8 integers.
U fingerprint(const Sig& v) {
    static constexpr U c[8]={0xd6e8feb86659fd93ULL,0xa0761d6478bd642fULL,
        0xe7037ed1a0b428dbULL,0x8ebc6af09c88c6e3ULL,0x589965cc75374cc3ULL,
        0x1d8e4e27c47d124fULL,0xeb44accab455d165ULL,0x9e3779b97f4a7c15ULL};
    U h=0;
    for(int i=0;i<8;++i)h+=c[i]*U(v[i]);
    return h;
}

const Sig target={863,0,797,0,797,0,797,0};
struct Link {
    U h;
    int prev;
    int i,j,t;
};
struct Stats {
    U links=0, probes=0, matches=0, joint=0;
    array<Entry,4> witness{};
#ifdef SAVE_LIFTS
    vector<array<Entry,4>> lifts;
#endif
};
U size_of(const Terms& w){
    U total=0;
    for(auto [x,y]:w)total+=U(x->size())*y->size();
    return total;
}

struct Key {U h; int pos;};
using Bins=vector<vector<Key>>;
Bins split(const vector<Entry>& data,int n){
    Bins bins(n);
    for(int i=0;i<int(data.size());++i){
        auto& v=data[i].key;
        int s=0;
        for(int j=0;j<8;++j)s+=v[j]*(j*j+3*j+1);
        bins[(s%n+n)%n].push_back({fingerprint(v),i});
    }
    return bins;
}
struct Part {
    Bins a,b;
};

void search(const Terms& left,const Terms& right,Stats& stats){
    U total=size_of(left),m=size_of(right);
    if(!total || !m)return;
    assert(total<=m && total<2000000000ULL);
    int nbin=total>4000000 ? 137 : total>500000 ? 19 : 1;
    int needbin=0;
    for(int j=0;j<8;++j)needbin+=target[j]*(j*j+3*j+1);
    vector<Part> parts;
    for(auto& p:left)parts.push_back({split(*p.first,nbin),split(*p.second,nbin)});
    for(auto& p:right)parts.push_back({split(*p.first,nbin),split(*p.second,nbin)});
    U lcount=0,rcount=0;
    for(int bin=0;bin<nbin;++bin){
    U n=0;
    for(int t=0;t<int(left.size());++t)for(int j=0;j<nbin;++j)
        n+=parts[t].a[j].size()*parts[t].b[(bin-j+nbin)%nbin].size();
    lcount+=n;
    int shift=63;
    while((1ULL<<(64-shift))<2*n)--shift;
    vector<int> first(1ULL<<(64-shift),-1);
    vector<U> mask(first.size()/4+1,0);
    vector<Link> links;
    links.reserve(n);
    for(int t=0;t<int(left.size());++t){
        for(int i=0;i<nbin;++i){
            auto& v=parts[t].b[(bin-i+nbin)%nbin];
            for(auto x:parts[t].a[i])for(auto y:v){
                U h=x.h+y.h;
                U ix=h>>shift;
                mask[ix>>2]|=U(1)<<((h>>12)&63);
                auto& head=first[ix];
                links.push_back({h,head,x.pos,y.pos,t});
                head=int(links.size())-1;
            }
        }
    }
    for(int r=0;r<int(right.size());++r){
        auto [c,d]=right[r];
        auto& part=parts[left.size()+r];
        for(int i=0;i<nbin;++i){
            auto& vec=part.b[(needbin+2*nbin-bin-i)%nbin];
            rcount+=part.a[i].size()*vec.size();
            for(auto s:part.a[i]){
            U y=fingerprint(target)-s.h;
            for(auto j:vec){
                U h=y-j.h;
                U ix=h>>shift;
                if(!((mask[ix>>2]>>((h>>12)&63))&1))continue;
                for(int k=first[ix];k!=-1;k=links[k].prev){
                    auto& l=links[k];
                    if(l.h!=h)continue;
                    auto& a=left[l.t].first->at(l.i);
                    auto& b=left[l.t].second->at(l.j);
                    auto& x=c->at(s.pos);
                    auto& z=d->at(j.pos);
                    bool ok=true;
                    for(int q=0;q<8;++q)
                        if(a.key[q]+b.key[q]+x.key[q]+z.key[q]!=target[q])ok=false;
                    if(ok){
                        array<Entry,4> w={a,b,x,z};
                        if(!stats.matches++)stats.witness=w;
                        if(compatible(w)){
                            ++stats.joint;
#ifdef SAVE_LIFTS
                            stats.lifts.push_back(w);
#endif
                        }
                    }
                }
            }
            }
        }
    }
    }
    assert(lcount==total && rcount==m);
    stats.links+=total;
    stats.probes+=m;
}

using SumTable=map<int,Terms>;
SumTable pairs(const Table& a,const Table& b){
    SumTable out;
    for(auto& [x,u]:a) for(auto& [y,v]:b)
        if(x+y<=73)out[x+y].push_back({&u,&v});
    return out;
}

Stats match_result(array<int,4> order,const vector<Table>& data){
    array<int,4> best=order;
    U minimum=~U(0);
    for(int i=0;i<3;++i){
        auto a=pairs(data[order[0]],data[order[1]]);
        auto b=pairs(data[order[2]],data[order[3]]);
        U n=0;
        for(auto& [x,v]:a) if(b.count(73-x))n+=size_of(v)+size_of(b.at(73-x));
        if(n<minimum){minimum=n;best=order;}
        rotate(order.begin()+1,order.begin()+2,order.end());
    }
    auto a=pairs(data[best[0]],data[best[1]]);
    auto b=pairs(data[best[2]],data[best[3]]);
    Stats total;
    for(auto& [x,v]:a)if(b.count(73-x)){
        auto& w=b.at(73-x);
        if(size_of(v)<=size_of(w))search(v,w,total);
        else search(w,v,total);
    }
    assert(total.links+total.probes==minimum);
    return total;
}

string match(array<int,4> order,const vector<Table>& data){
    auto total=match_result(order,data);
    ostringstream out;
    out<<"M "<<total.links<<" "<<total.probes<<" "<<total.matches<<" "<<total.joint;
    if(total.matches)for(auto& e:total.witness) for(auto x:e.key)out<<" "<<x;
    return out.str();
}

#ifndef SAVE_LIFTS
int main(){
    cells();
    vector<Table> data;
    vector<Profile> todo;
    Profile r; int limit;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]>>limit){
        if(limit==-1)todo.push_back(r);
        else data.push_back(enumerate(r,limit));
    }
    for(int i=0;i<int(todo.size());i+=4){
        vector<future<string>> batch;
        for(int j=i;j<min(i+4,int(todo.size()));++j)
            batch.push_back(async(launch::async,match,todo[j],cref(data)));
        for(auto& v:batch)cout<<v.get()<<endl;
    }
}
#endif
