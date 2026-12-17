// C6 and C11 reflections, with the six squares of C13 acting as multipliers.
#define SAVE_LIFTS
#include "six143.cpp"
using Cells = array<array<int,3>,4>;
struct Item24 {
    Sig sig;
    U key;
    int cost;
    Cells words;
    unsigned parity;
};
int sign0(int e){return ((11-e)/2)%2 ? -1 : 1;}
map<int,vector<array<int,3>>> pool;
vector<Item24> build24(const Profile& r){
    vector<Item24> out;
    for(auto a:pool[r[0]])for(auto b:pool[r[1]])for(auto c:pool[r[2]])for(auto d:pool[r[3]]){
        Cells rows={a,b,c,d};
        int u[4],v[4],cost=0;
        unsigned parity=0;
        for(int i=0;i<4;i++){
            auto [e,x,y]=rows[i];
            u[i]=e-(x+y)/2;
            v[i]=(x-y)/2;
            int b0=(sign0(x)+sign0(y))/2,d0=sign0(e)+12*b0;
            cost+=coeff[0][i]*((d0*d0-1)/24+5*abs((x+y)/2-b0));
            // Count minus signs at y=0 and on the five pairs {y,-y} modulo 2.
            int h=(i==0||i==3)?0:6;
            for(auto q:{e,x,y}){
                parity^=((((11-q)/2)&1)+2*(((11-q)/4)&1))<<h;
                h+=2;
            }
        }
        Sig z;
        bool ok=true;
        for(int k:{0,3,1,2}){
            int x=0,y=0;
            for(int j=0;j<4;j++){x+=coeff[k][j]*u[j];y+=coeff[k][j]*v[j];}
            int e=x*x+13*y*y,f=2*x*y;
            if(e>3452 || (3452-e)*(3452-e)<13*f*f){ok=false;break;}
            z[2*k]=e;z[2*k+1]=f;
        }
        if(!ok)continue;
        out.push_back({z,fingerprint(z),cost,rows,parity});
    }
    return out;
}
Sig goal={3452,0,3452,0,3452,0,3452,0};
using A=vector<Item24>;
using Bin=vector<vector<int>>;
constexpr int m=79;
int bucket(const Sig& z){
    int n=0;
    for(int j=0;j<8;j++)n+=(j*4+j*j+1)*z[j];
    return (n%m+m)%m;
}
Bin bins24(const A& a){
    Bin result(m);
    for(int j=0;j<int(a.size());j++)result[bucket(a[j].sig)].push_back(j);
    return result;
}
void test24(array<A*,4> v){
    sort(v.begin(),v.end(),[](auto x,auto y){return x->size()<y->size();});
    if(v[0]->size()*v[3]->size()>v[1]->size()*v[2]->size()){
        swap(v[0],v[1]);swap(v[2],v[3]);
    }
    auto& a=*v[0];auto& b=*v[3];auto& c=*v[1];auto& d=*v[2];
    auto aa=bins24(a),bb=bins24(b),cc=bins24(c),dd=bins24(d);
    auto need=fingerprint(goal);
    int t=bucket(goal);
    U matches=0,valid=0,hits=0,left=0,right=0;
    for(int i=0;i<m;i++){
        struct Pair{U key;int x,y,prev;};
        vector<int> first(1<<20,-1);
        vector<Pair> pairs;
        pairs.reserve(1000000);
        for(int j=0;j<m;j++)
        for(auto x:aa[j])for(auto y:bb[(i+m-j)%m]){
            U key=a[x].key+b[y].key;
            auto& head=first[key>>44];
            pairs.push_back({key,x,y,head});
            head=int(pairs.size())-1;
        }
        left+=pairs.size();
        for(int j=0;j<m;j++){
        right+=cc[j].size()*dd[(t+2*m-i-j)%m].size();
        for(auto x:cc[j])for(auto y:dd[(t+2*m-i-j)%m]){
            U h=need-c[x].key-d[y].key;
            for(int k=first[h>>44];k!=-1;k=pairs[k].prev){
                auto& p=pairs[k];
                if(h!=p.key)continue;
                auto& f=a[p.x];auto& g=b[p.y];
                bool ok=true;
                for(int l=0;l<8;l++)if(f.sig[l]+g.sig[l]+c[x].sig[l]+d[y].sig[l]!=goal[l])ok=false;
                if(!ok)continue;
                ++matches;
                int cost=f.cost+g.cost+c[x].cost+d[y].cost;
                if(cost>122 || (122-cost)%4)continue;
                ++valid;
                if((f.parity^g.parity^c[x].parity^d[y].parity)!=1)continue;
                ++hits;
                if(hits==1)for(auto e:{f,g,c[x],d[y]}){
                    for(auto [u,v,w]:e.words)cerr<<"("<<u<<","<<v<<","<<w<<")";
                    cerr<<" "<<e.cost<<endl;
                }
            }
        }
        }
    }
    assert(left==a.size()*b.size() && right==c.size()*d.size());
    cout<<"M "<<matches<<" "<<valid<<" "<<hits<<" "<<left+right<<endl;
}
int main(){
    for(int i=-11;i<=11;i+=2)for(int j=-11;j<=11;j+=2)for(int k=-11;k<=11;k+=2)
        pool[i+6*(j+k)].push_back({i,j,k});
    vector<A> data;
    Profile r;int limit;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]>>limit){
        if(limit==-1)test24({&data[r[0]],&data[r[1]],&data[r[2]],&data[r[3]]});
        else{
            data.push_back(build24(r));
            cout<<data.back().size()<<endl;
        }
    }
}
