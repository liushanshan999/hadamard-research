// Combine all phases of the same projected energy before matching real parts.
#define main legacy_lift143_main
#include "lift143.cpp"
#undef main
#include <unordered_map>

using Keys = vector<U>;
struct Tally {
    U representatives=0,phases=0,groups=0,probes=0,possible=0,exact=0;
};

// For fixed orbit values A_i, fingerprint(sum_k corr(sum_i coeff[k][i] A_i))
// is a quadratic form in the four rows. Precompute its six cross tables.
U weight[4][4][2];
void init_weights(){
    for(int i=0;i<4;++i)for(int j=0;j<4;++j)for(int t=0;t<2;++t){
        Gram v{};
        for(int k=0;k<4;++k)v[2*k+t]=coeff[k][i]*coeff[k][j];
        weight[i][j][t]=fingerprint(v);
    }
}
U cross_term(const Row& a,const Row& b,int i,int j){
    U sum=0;
    for(int t=0;t<2;++t){
        int x=0;
        for(int r=0;r<13;++r){
            int s=labels[r],l=labels[(r+1+t)%13];
            x+=a[s]*b[l];
            if(i!=j)x+=b[s]*a[l];
        }
        sum+=weight[i][j][t]*U(x);
    }
    return sum;
}
U fixed_term(const D& u){
    U sum=0;
    for(int i=0;i<4;++i)for(int j=i;j<4;++j)sum+=cross_term(u[i],u[j],i,j);
    return sum;
}
struct Variable {
    array<vector<Row>,4> o;
    Keys raw,unique_keys;
};
Variable variable_terms(const Choice& w){
    Variable v0;
    auto& o=v0.o;
    for(int i=0;i<4;++i){
        o[i]=signs_for(w.support[i],w.phase[i]);
        assert(!o[i].empty() && o[i].size()<=6);
    }
    U s[4][6],p[4][4][6][6];
    for(int i=0;i<4;++i)for(int x=0;x<int(o[i].size());++x){
        s[i][x]=cross_term(o[i][x],o[i][x],i,i);
        for(int j=i+1;j<4;++j)for(int y=0;y<int(o[j].size());++y)
            p[i][j][x][y]=cross_term(o[i][x],o[j][y],i,j);
    }
    auto& out=v0.raw;
    out.reserve(o[0].size()*o[1].size()*o[2].size()*o[3].size());
    for(int a=0;a<int(o[0].size());++a)for(int b=0;b<int(o[1].size());++b){
        U h=s[0][a]+s[1][b]+p[0][1][a][b];
        for(int c=0;c<int(o[2].size());++c){
            U v=h+s[2][c]+p[0][2][a][c]+p[1][2][b][c];
            for(int d=0;d<int(o[3].size());++d)
                out.push_back(11*(v+s[3][d]+p[0][3][a][d]+p[1][3][b][d]+p[2][3][c][d]));
        }
    }
    auto& unique_keys=v0.unique_keys;
    unique_keys=out;
    sort(unique_keys.begin(),unique_keys.end());
    unique_keys.erase(unique(unique_keys.begin(),unique_keys.end()),unique_keys.end());
    return v0;
}
U support_key(const Choice& w){
    U key=0;
    for(int i=0;i<4;++i){
        for(int x:w.support[i])key=2*key+x;
        key=32*key+(w.phase[i]+13);
    }
    return key;
}
unordered_map<U,Variable> cached;
struct Set {
    Keys re;
    unordered_map<U,Keys> im;
    const vector<Choice>* origin=nullptr;
};
Set collect(const vector<Choice>& options){
    Set group;
    group.origin=&options;
    auto& out=group.re;
    for(auto& w:options){
        U p=fixed_term(w.u);
        auto [it,inserted]=cached.try_emplace(support_key(w));
        if(inserted)it->second=variable_terms(w);
        for(auto h:it->second.unique_keys)out.push_back(p+h);
    }
    if(options.size()>1){
        sort(out.begin(),out.end());
        out.erase(unique(out.begin(),out.end()),out.end());
    }
    return group;
}

// The imaginary components are linear in C. Expand them only for groups
// that actually have a real match, keeping every sign choice per hash.
const Keys& imag(Set& s,U key){
    if(!s.im.empty())return s.im.at(key);
    s.im.reserve(s.re.size());
    for(auto& w:*s.origin){
        auto& v=cached.at(support_key(w));
        U fixed=fixed_term(w.u);
        U t[4][6]={};
        auto& o=v.o;
        for(int j=0;j<4;++j)for(int q=0;q<int(o[j].size());++q){
            auto& b=o[j][q];
            for(int i=0;i<4;++i)for(int h=0;h<2;++h){
                auto& a=w.u[i];
                int x=0;
                for(int r=0;r<13;++r){
                    int y=labels[r],z=labels[(r+1+h)%13];
                    x+=a[y]*b[z]-b[y]*a[z];
                }
                t[j][q]+=weight[i][j][h]*U(x);
            }
        }
        int n=0;
        for(int a=0;a<int(o[0].size());++a)for(int b=0;b<int(o[1].size());++b)
        for(int c=0;c<int(o[2].size());++c)for(int d=0;d<int(o[3].size());++d){
            U h=t[0][a]+t[1][b]+t[2][c]+t[3][d];
            s.im[fixed+v.raw[n++]].push_back(min(h,-h));
        }
        assert(n==int(v.raw.size()));
    }
    assert(s.im.size()==s.re.size());
    for(auto& [h,a]:s.im){
        sort(a.begin(),a.end());
        a.erase(unique(a.begin(),a.end()),a.end());
    }
    return s.im.at(key);
}
bool aligned(const Keys& a,const Keys& b,const Keys& c,const Keys& d){
    for(auto x:a)for(auto y:b)for(auto z:c)for(auto w:d){
        U p=x+y,q=x-y,r=z+w,s=z-w;
        if(p==r || p==-r || p==s || p==-s || q==r || q==-r || q==s || q==-s)return true;
    }
    return false;
}

// The sum is linear modulo 2^64. A hit only triggers the direct exact checker.
bool potential(array<Set*,4> v,Tally& t){
    sort(v.begin(),v.end(),[](auto a,auto b){return a->re.size()<b->re.size();});
    if(v[0]->re.size()*v[3]->re.size()>v[1]->re.size()*v[2]->re.size()){
        swap(v[0],v[1]);
        swap(v[2],v[3]);
    }
    auto& a=v[0]->re;auto& b=v[3]->re;auto& c=v[1]->re;auto& d=v[2]->re;
    U n=a.size()*b.size();
    t.probes+=n+c.size()*d.size();
    assert(n>0);
    // Fallback to the ungrouped exact checker for very large tables.
    if(n>4000000 || a.size()>65535 || b.size()>65535)return true;
    int shift=63;
    while((1ULL<<(64-shift))<2*n)--shift;
    U mask=(1ULL<<(64-shift))-1;
    vector<U> seen(mask+1,0);
    const U low=0xffffffffULL;
    for(int i=0;i<int(a.size());++i)for(int j=0;j<int(b.size());++j){
        U h=a[i]+b[j];
        U pos=h>>shift;
        while(seen[pos])pos=(pos+1)&mask;
        seen[pos]=((1+(U(i)<<16)+j)<<32)|(h&low);
    }
    for(U x:c)for(U y:d){
        U h=-x-y;
        for(U pos=h>>shift;seen[pos];pos=(pos+1)&mask)if((seen[pos]&low)==(h&low)){
            U id=(seen[pos]>>32)-1;
            U u=a[id>>16],z=b[id&65535];
            if(u+z==h && aligned(imag(*v[0],u),imag(*v[3],z),imag(*v[1],x),imag(*v[2],y)))return true;
        }
    }
    return false;
}
void exact(array<vector<Choice>*,4> vs,Tally& t){
    Result result{};
    for(auto& a:*vs[0])for(auto& b:*vs[1])for(auto& c:*vs[2])for(auto& d:*vs[3]){
        array<Choice*,4> q={&a,&b,&c,&d};
        array<const vector<Lift>*,4> ps;
        for(int i=0;i<4;++i){
            if(q[i]->values.empty())q[i]->values=lifts(*q[i]);
            ps[i]=&q[i]->values;
        }
        compare(ps,result);
    }
    t.exact+=result.full;
}
void merged(const array<Entry,4>& w,Tally& t){
    array<Elements,4> sets;
    for(int i=0;i<4;++i)sets[i]=possibilities(words.at(w[i].begin));
    sort(sets.begin(),sets.end(),[](auto& a,auto& b){return a.size()<b.size();});
    using Options=vector<Choice>;
    unordered_map<U,vector<pair<Options*,Options*>>> left;
    left.reserve(sets[0].size()*sets[3].size());
    for(auto& a:sets[0])for(auto& b:sets[3])left[a.first+b.first].push_back({&a.second,&b.second});
    const U need=3452ULL*0x0001000100010001ULL;
    map<Options*,Set> computed;
    for(auto& c:sets[1])for(auto& d:sets[2]){
        auto it=left.find(need-c.first-d.first);
        if(it==left.end())continue;
        for(auto [a,b]:it->second){
            array<Options*,4> vs={a,b,&c.second,&d.second};
            array<Set*,4> ks;
            ++t.groups;
            t.phases+=a->size()*b->size()*c.second.size()*d.second.size();
            for(int k=0;k<4;++k){
                auto [pos,inserted]=computed.try_emplace(vs[k]);
                if(inserted)pos->second=collect(*vs[k]);
                ks[k]=&pos->second;
            }
            if(potential(ks,t)){
                ++t.possible;
                exact(vs,t);
            }
        }
    }
}
// Multiplication by 2 in C13 swaps the two real shift classes simultaneously.
using Orbit = array<pair<int,Sig>,4>;
Orbit name_of(const array<Entry,4>& w,bool flip){
    Orbit key;
    for(int i=0;i<4;++i){
        auto& list=words.at(w[i].begin);
        assert(!list.empty());
        key[i]={list[0].profile,w[i].key};
        if(flip)for(int k=1;k<8;k+=2)key[i].second[k]*=-1;
    }
    sort(key.begin(),key.end());
    return key;
}
#ifndef BATCH143_TEST
int main(){
    cells();
    init_weights();
    vector<Table> data;
    vector<pair<Profile,int>> inputs;
    Profile r;int limit;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]>>limit){
        if(limit==-1)break;
        data.push_back(enumerate(r,limit));
        inputs.push_back({r,limit});
    }
    assert(limit==-1);
    auto stats=match_result(r,data);
    for(auto& w:stats.lifts)for(auto& x:w)words[x.begin];
    for(int i=0;i<int(data.size());++i)scan(inputs[i].first,inputs[i].second,i,data[i]);
    // A time shift by three preserves the reflection and every energy.
    for(auto& [key,list]:words){
        assert(!list.empty());
        auto p=inputs.at(list[0].profile).first;
        if(p[0]!=p[3] || p[1]!=p[2])continue;
        set<D> seen;
        vector<Source> out;
        for(auto& src:list){
            D d=src.d;
            reverse(d.begin(),d.end());
            D opp=d;
            for(auto& row:opp){
                swap(row[1],row[3]);
                swap(row[2],row[4]);
            }
            if(seen.insert(min(src.d,min(d,opp))).second)out.push_back(src);
        }
        list.swap(out);
    }
    Tally t{};
    set<Orbit> seen;
    for(auto& w:stats.lifts){
        if(!seen.insert(min(name_of(w,false),name_of(w,true))).second)continue;
        ++t.representatives;
        merged(w,t);
        if(cached.size()>25000)cached.clear();
        if(t.representatives%1000==0)cerr<<"progress "<<t.representatives<<" "<<t.groups<<" "<<t.probes<<" "<<t.possible<<endl;
    }
    cout<<"L "<<stats.matches<<" "<<stats.joint<<" "<<t.representatives<<" "<<t.groups
        <<" "<<t.phases<<" "<<t.probes<<" "<<t.possible<<" "<<t.exact<<endl;
}
#endif
