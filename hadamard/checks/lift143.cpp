// Recover the actual orbit sums underlying the two projected signatures.
#define SAVE_LIFTS
#include "six143.cpp"
using D = array<Row,4>;
using A4 = array<int,4>;
struct Source { D d; int profile; };
map<unsigned,vector<Source>> words;

void scan(Profile r,int limit,int profile,const Table& groups){
    auto& A=rows[r[0]]; auto& B=rows[r[1]]; auto& C=rows[r[2]]; auto& D0=rows[r[3]];
    for(auto& a:A)for(auto& b:B){
        int h=a.cost+2*b.cost;
        if(h>limit)break;
        for(auto& c:C){
            int g=h+2*c.cost;
            if(g>limit)break;
            for(auto& d:D0){
                int u=g+d.cost;
                if(u>limit)break;
                Sig v;
                if(!(channel(a.v,b.v,c.v,d.v,0,v) && channel(a.v,b.v,c.v,d.v,3,v)
                     && channel(a.v,b.v,c.v,d.v,1,v) && channel(a.v,b.v,c.v,d.v,2,v)))continue;
                auto& list=groups.at(u);
                auto it=lower_bound(list.begin(),list.end(),Entry{v,0,0});
                assert(it!=list.end() && it->key==v);
                auto key=it->begin;
                auto dest=words.find(key);
                if(dest==words.end())continue;
                D orig={a.v,b.v,c.v,d.v};
                D opposite=orig;
                for(auto& row:opposite){
                    swap(row[1],row[3]);
                    swap(row[2],row[4]);
                }
                if(orig<=opposite)dest->second.push_back({orig,profile});
            }
        }
    }
}

using Gram = array<int,8>;
struct Lift {
    Gram re,im;
    U key;
};
struct Choice {
    D u, support;
    A4 phase, u_corr;
    int word;
    vector<Lift> values;
};

// The two 11-channel cosine components must satisfy U*U + 11 C*C = 3452 delta.
using Elements = map<U,vector<Choice>>;
Elements possibilities(const vector<Source>& v){
    Elements out;
    for(int pos=0;pos<int(v.size());++pos){
        auto& d=v[pos].d;
        Choice w{};
        w.word=pos;
        int u[4]={};
        for(int i=0;i<4;++i){
            for(int t=0;t<5;++t){
                int b=(d[i][t]>1)-(d[i][t]<-1);
                w.u[i][t]=d[i][t]-11*b;
                w.support[i][t]=1-abs(b);
                for(int k=0;k<4;++k)u[k]+=coeff[k][i]*w.u[i][t]*(t?3:1);
            }
        }
        for(int k=0;k<4;++k)for(int j=0;j<5;++j){
            int uk=0;
            for(int i=0;i<4;++i)uk+=coeff[k][i]*w.u[i][j];
            w.u_corr[k]+=(j?3:1)*uk*uk;
        }
        auto a=possibleC(project(d[0])),b=possibleC(project(d[1]));
        auto c=possibleC(project(d[2])),e=possibleC(project(d[3]));
        for(int x:a)for(int y:b)for(int z:c)for(int t:e){
            w.phase={x,y,z,t};
            if(w.phase<A4{-x,-y,-z,-t})continue;
            U key=0;
            for(int k=0;k<4;++k){
                int r=x+coeff[k][1]*y+coeff[k][2]*z+coeff[k][3]*t;
                int en=u[k]*u[k]+11*r*r;
                if(en>3452)break;
                key+=U(en)<<(16*k);
                if(k==3)out[key].push_back(w);
            }
        }
    }
    return out;
}

vector<Row> signs_for(const Row& r,int s){
    vector<Row> out;
    for(int h=0;h<32;++h){
        Row v{};
        int tot=0;
        bool ok=true;
        for(int j=0;j<5;++j){
            bool flip=(h>>j)&1;
            if(!r[j] && flip){ok=false;break;}
            v[j]=r[j]*(flip?-1:1);
            tot+=(j?3:1)*v[j];
        }
        if(ok && tot==s)out.push_back(v);
    }
    return out;
}

// At nonzero 13-shifts we retain both the real and imaginary parts.
vector<Lift> lifts(const Choice& w){
    array<vector<Row>,4> opts;
    for(int i=0;i<4;++i)opts[i]=signs_for(w.support[i],w.phase[i]);
    vector<Lift> out;
    for(auto& a:opts[0])for(auto& b:opts[1])for(auto& c:opts[2])for(auto& d:opts[3]){
        D p={a,b,c,d};
        Lift v{};
        bool legal=true;
        for(int k=0;k<4;++k){
            int x[5]={},y[5]={};
            for(int i=0;i<4;++i)for(int j=0;j<5;++j){
                x[j]+=coeff[k][i]*w.u[i][j];
                y[j]+=coeff[k][i]*p[i][j];
            }
            int energy=w.u_corr[k];
            for(int j=0;j<5;++j)energy+=11*(j?3:1)*y[j]*y[j];
            if(energy>3452){legal=false;break;}
            for(int j=0;j<13;++j)for(int h=1;h<=2;++h){
                int t=labels[j],l=labels[(j+h)%13];
                v.re[2*k+h-1]+=x[t]*x[l]+11*y[t]*y[l];
                v.im[2*k+h-1]+=x[t]*y[l]-y[t]*x[l];
            }
        }
        if(legal){
            v.key=fingerprint(v.re);
            out.push_back(v);
        }
    }
    return out;
}

struct Result {
    U quads=0, residue=0, full=0;
};

struct Ticket {
    U key;
    unsigned prev;
    unsigned short a,b;
};
void compare(array<const vector<Lift>*,4> ps,Result& result){
    sort(ps.begin(),ps.end(),[](auto a,auto b){return a->size()<b->size();});
    if(ps[0]->size()*ps[3]->size()>ps[1]->size()*ps[2]->size()){
        swap(ps[0],ps[1]);
        swap(ps[2],ps[3]);
    }
    auto& a=*ps[0];auto& b=*ps[3];auto& c=*ps[1];auto& d=*ps[2];
    assert(a.size()<65536 && b.size()<65536);
    int shift=63;
    U n=a.size()*b.size();
    while((1ULL<<(64-shift))<n*2)--shift;
    vector<unsigned> first(1ULL<<(64-shift),0);
    vector<U> mask(first.size()/4+1,0);
    vector<Ticket> pairs;
    pairs.reserve(n+1);
    pairs.push_back({});
    for(unsigned short i=0;i<a.size();++i)for(unsigned short j=0;j<b.size();++j){
        U key=a[i].key+b[j].key;
        auto& current=first[key>>shift];
        mask[(key>>shift)>>2]|=1ULL<<((key>>8)&63);
        pairs.push_back({key,current,i,j});
        current=unsigned(pairs.size()-1);
    }
    vector<U> hashes;
    hashes.reserve(d.size());
    for(auto& x:d)hashes.push_back(x.key);
    for(auto& x:c)for(int j=0;j<int(d.size());++j){
        U h=-x.key-hashes[j];
        if(!((mask[(h>>shift)>>2]>>((h>>8)&63))&1))continue;
        for(unsigned t=first[h>>shift];t;t=pairs[t].prev){
            auto& e=pairs[t];
            if(e.key!=h)continue;
            auto& l=a[e.a];auto& r=b[e.b];auto& y=d[j];
            bool exact=true;
            for(int k=0;k<8;++k)if(l.re[k]+r.re[k]+x.re[k]+y.re[k])exact=false;
            if(!exact)continue;
            for(int i1:{-1,1})for(int i2:{-1,1})for(int i3:{-1,1}){
                bool ok=true;
                for(int k=0;k<8;++k)if(l.im[k]+i1*r.im[k]+i2*x.im[k]+i3*y.im[k])ok=false;
                if(ok)++result.full;
            }
        }
    }
}
void check(const array<Entry,4>& w,Result& result){
    array<Elements,4> sets;
    for(int i=0;i<4;++i)sets[i]=possibilities(words.at(w[i].begin));
    sort(sets.begin(),sets.end(),[](auto& a,auto& b){return a.size()<b.size();});
    map<U,vector<pair<U,U>>> left;
    for(auto& a:sets[0])for(auto& b:sets[3])left[a.first+b.first].push_back({a.first,b.first});
    U need=3452ULL*0x0001000100010001ULL;
    for(auto& c:sets[1])for(auto& d:sets[2]){
        auto it=left.find(need-c.first-d.first);
        if(it==left.end())continue;
        for(auto [i,j]:it->second)for(auto& a:sets[0].at(i))for(auto& b:sets[3].at(j))
            for(auto& f:c.second)for(auto& g:d.second){
                ++result.quads;
                array<Choice*,4> q={&a,&b,&f,&g};
                array<const vector<Lift>*,4> ps;
                bool possible=true;
                for(int k=0;k<4;++k){
                    if(q[k]->values.empty())q[k]->values=lifts(*q[k]);
                    ps[k]=&q[k]->values;
                    if(ps[k]->empty()){possible=false;break;}
                }
                if(!possible)continue;
                ++result.residue;
                compare(ps,result);
            }
    }
}

int main(){
    cells();
    vector<Table> data;
    vector<pair<Profile,int>> inputs;
    vector<Profile> todo;
    Profile r; int limit;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]>>limit){
        if(limit==-1)todo.push_back(r);
        else{
            data.push_back(enumerate(r,limit));
            inputs.push_back({r,limit});
        }
    }
    vector<Stats> results;
    for(auto& p:todo){
        auto stats=match_result(p,data);
        for(auto& w:stats.lifts)for(auto& x:w)words[x.begin];
        results.push_back(move(stats));
    }
    for(int i=0;i<int(data.size());++i)scan(inputs[i].first,inputs[i].second,i,data[i]);
    for(int i=0;i<int(results.size());i+=3){
        vector<future<Result>> pending;
        for(int j=i;j<min(i+3,int(results.size()));++j)
            pending.push_back(async(launch::async,[&,j]{
                Result val{};
                for(auto& w:results[j].lifts)check(w,val);
                return val;
            }));
        for(auto& fut:pending){
            auto& stats=results[i+(&fut-pending.data())];
            auto val=fut.get();
            cout<<"L "<<stats.matches<<" "<<stats.joint<<" "<<val.quads<<" "<<val.residue<<" "<<val.full<<endl;
        }
    }
}
