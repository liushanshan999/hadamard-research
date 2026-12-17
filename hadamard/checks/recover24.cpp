// Recover every ordered projection passing the parity check, grouping by XOR
// instead of the linear bucket used by quarter143.cpp.
#define main previous_quarter_main
#include "quarter143.cpp"
#undef main
#include <unordered_map>

using Classes = array<vector<const Item24*>,4096>;
Classes classify(const A& items){
    Classes result;
    for(auto& x:items)result.at(x.parity).push_back(&x);
    return result;
}

int main(){
    for(int i=-11;i<=11;i+=2)for(int j=-11;j<=11;j+=2)for(int k=-11;k<=11;k+=2)
        pool[i+6*(j+k)].push_back({i,j,k});
    Profile r;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]){
        vector<A> tables;
        tables.push_back(build24(r));
        for(int i=1;i<4;i++){
            for(int& v:r)cin>>v;
            tables.push_back(build24(r));
        }
        vector<Classes> bins;
        for(auto& v:tables)bins.push_back(classify(v));
        vector<vector<pair<int,int>>> parts(8192);
        for(int k:{0,2})for(int i=0;i<4096;++i)if(!bins[k][i].empty())
            for(int j=0;j<4096;++j)if(!bins[k+1][j].empty())
                parts[k*2048+(i^j^(k/2))].push_back({i,j});
        for(int h=0;h<4096;++h){
            if(parts[h].empty() || parts[h+4096].empty())continue;
            unordered_multimap<U,pair<const Item24*,const Item24*>> left;
            for(auto [i,j]:parts[h])for(auto a:bins[0][i])for(auto b:bins[1][j])
                if(a->cost+b->cost<=122)left.emplace(a->key+b->key,make_pair(a,b));
            for(auto [i,j]:parts[h+4096])for(auto c:bins[2][i])for(auto d:bins[3][j]){
                auto [it,end]=left.equal_range(fingerprint(goal)-c->key-d->key);
                for(;it!=end;++it){
                    auto [a,b]=it->second;
                    int rest=122-a->cost-b->cost-c->cost-d->cost;
                    if(rest<0 || rest%4)continue;
                    bool ok=true;
                    for(int t=0;t<8;++t)if(a->sig[t]+b->sig[t]+c->sig[t]+d->sig[t]!=goal[t])ok=false;
                    if(!ok)continue;
                    for(auto v:{a,b,c,d})for(auto row:v->words)for(int x:row)cout<<x<<" ";
                    cout<<"\n";
                }
            }
        }
        cout<<"end"<<endl;
    }
}
