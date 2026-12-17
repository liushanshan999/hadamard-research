// Exact AA* + r(AA*) = 2 for the reflection of one factor of C3 x C23.
#ifdef NDEBUG
#error Compile without NDEBUG to retain census checks.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#if defined(_MSC_VER)
#include <intrin.h>
#endif

using namespace std;
using M=uint32_t;
using H=uint64_t;
constexpr M all=(1u<<23)-1;
inline int pc(M x) {
#if defined(_MSC_VER)
    return __popcnt(x);
#else
    return __builtin_popcount(x);
#endif
}
inline M rot(M a,int b) {return ((a<<b)|(a>>(23-b)))&all;}
struct F {
    M p=0,m=0;
    int operator[](int j)const{return ((p>>j)&1)+2*((m>>j)&1);}
    H key()const {return (H(m)<<23)|p;}
    F operator+(F y)const{
        M z=all^p^m,w=all^y.p^y.m;
        return {(z&y.p)|(p&w)|(m&y.m),(z&y.m)|(m&w)|(p&y.p)};
    }
    F operator*(F y)const{
        F v;
        for(int i=0;i<23;++i) {
            if(p>>i&1)v=v+F{rot(y.p,i),rot(y.m,i)};
            if(m>>i&1)v=v+F{rot(y.m,i),rot(y.p,i)};
        }
        return v;
    }
};
using Vec=array<int,11>;
// One base-three entry per nibble. At most three reduced entries are summed.
constexpr H ONE=0x11111111111ULL;
inline H plus3(H x,H y) {
    H z=x+y;
    return z-3*(((z+5*ONE)>>3)&ONE);
}
inline bool is0(H z) {
    return !(((z^(z>>1)^(z>>2))|(z&(z>>2)))&ONE);
}
Vec add3(Vec x,const Vec& y,int k=1) {
    for(int i=0;i<11;++i)x[i]=(x[i]+k*y[i])%3;
    return x;
}
H pack(const Vec& v) {
    H u=0;
    for(int i=0;i<11;++i)u|=H(v[i]%3)<<(4*i);
    return u;
}
int dist(int i,int j) {
    int d=abs(i-j);
    assert(d>0);
    return min(d,23-d)-1;
}
struct Color {
    M p[3]{};
    H self=0;
    int copies=1;
};
struct Result {
    H n=0;
    array<M,3> ex{};
};
map<array<int,3>,Result> result;
H attempts=0,exams=0,total=0;
struct Solver {
    F u;
    int mult=0;
    M zero=0;
    vector<int> indices;
    Vec piv[11]{};
    H coeff[23][23]{};
    H need=0;
    vector<Color> A,B,C;
    unordered_map<H,vector<M>> full;
    Vec reduce(Vec v) {
        for(int k=0;k<11;++k)if(v[k] && piv[k][k])v=add3(v,piv[k],3-v[k]);
        return v;
    }
    Vec base(M b) {
        Vec y{};
        while(b) {
            int i=pc((b&-b)-1);
            for(int j:indices)if(i!=j)y[dist(i,j)]+=u[j];
            b&=b-1;
        }
        for(int& x:y)x%=3;
        return y;
    }
    void prepare(F w,int m) {
        u=w;mult=m;zero=all^u.p^u.m;
        for(int i=0;i<23;++i)if(u[i])indices.push_back(i);
        for(int i=0;i<23;++i)if(zero>>i&1) {
            Vec v=reduce(base(1u<<i));
            for(int j=0;j<11;++j)if(v[j]) {
                if(v[j]==2)v=add3(v,v);
                piv[j]=v;break;
            }
        }
        M z=zero;
        while(true) {
            full[pack(base(u.m|z))].push_back(z);
            if(!z)break;
            z=(z-1)&zero;
        }
        need=pack(reduce(base(u.m)));
        for(int i:indices)for(int j:indices)if(i!=j) {
            Vec v{};
            v[dist(i,j)]=u[i]*u[j]%3;
            coeff[i][j]=pack(reduce(v));
        }
    }
    vector<Color> block(int first,int last,bool canonical) {
        vector<Color> out;
        auto rec=[&](auto&& self,int i,Color w,int hi)->void{
            if(i==last) {
                if(canonical)w.copies=hi?6:3;
                out.push_back(w);
                return;
            }
            int t=indices[i];
            for(int k=0;k<3 && (!canonical||k<=hi+1);++k) {
                Color v=w;
                for(M x=w.p[k];x;x&=x-1)v.self=plus3(v.self,coeff[t][pc((x&-x)-1)]);
                v.p[k]|=1u<<t;
                self(self,i+1,v,max(k,hi));
            }
        };
        rec(rec,first,Color{},-1);
        return out;
    }
    vector<H> table(const vector<Color>& a,const vector<Color>& b,bool withSelf) {
        vector<H> out;
        out.reserve(a.size()*b.size());
        for(const auto& x:a) {
            H val[3][23]{};
            for(int l=0;l<3;++l)for(M p=x.p[l];p;p&=p-1) {
                int i=pc((p&-p)-1);
                for(int j:indices)val[l][j]=plus3(val[l][j],coeff[i][j]);
            }
            for(const auto& y:b) {
                H w=withSelf?plus3(plus3(x.self,y.self),need):0;
                for(int l=0;l<3;++l)for(M p=y.p[l];p;p&=p-1)
                    w=plus3(w,val[l][pc((p&-p)-1)]);
                out.push_back(w);
            }
        }
        return out;
    }
    void inspect(const Color& x,const Color& y,const Color& z) {
        ++exams;
        M p[3]={x.p[0]|y.p[0]|z.p[0],x.p[1]|y.p[1]|z.p[1],x.p[2]|y.p[2]|z.p[2]};
        Vec v{};
        for(int k=0;k<3;++k) {
            M a=p[k]&u.p,b=p[k]&u.m;
            for(int j=1;j<=11;++j) v[j-1]+=pc(a&rot(b,j))+pc(b&rot(a,j))+2*pc(a&rot(a,j))+2*pc(b&rot(b,j));
        }
        auto it=full.find(pack(v));
        if(it==full.end())return;
        for(auto h:it->second) {
            array<M,3> a={(u.m|h)^p[0],(u.m|h)^p[1],(u.m|h)^p[2]};
            for(int i=0;i<3;++i)for(int j=0;j<=11;++j) {
                int val=0;
                for(int k=0;k<3;++k) {
                    M b=rot(a[(k+i)%3],j);
                    M c=rot(a[(k+3-i)%3],j);
                    val+=pc(a[k]&b)+pc(a[k]&c);
                }
                assert(val%3==2*int(!i&&!j));
            }
            array<int,3> w={pc(a[0]),pc(a[1]),pc(a[2])};
            sort(w.begin(),w.end());
            H amount=H(x.copies)*mult*23;
            result[w].n+=amount;
            result[w].ex=a;
            total+=amount;
        }
    }
    void solve() {
        int n=int(indices.size());
        if(n==1) {
            assert(false);
            return;
        }
        int t=(n+2)/3+1,r=(n-t)/2;
        A=block(0,t,true);
        B=block(t,n-r,false);
        C=block(n-r,n,false);
        auto ab=table(A,B,true),ac=table(A,C,false),bc=table(B,C,false);
        for(int i=0;i<int(A.size());++i)for(int k=0;k<int(C.size());++k)
            ac[i*C.size()+k]=plus3(ac[i*C.size()+k],C[k].self);
        attempts+=A.size()*B.size()*C.size();
        for(int j=0;j<int(B.size());++j) {
            const H* z=&bc[j*C.size()];
            for(int i=0;i<int(A.size());++i) {
                H q=ab[i*B.size()+j];
                const H* y=&ac[i*C.size()];
                for(int k=0;k<int(C.size());++k)
                    if(is0(q+y[k]+z[k]))inspect(A[i],B[j],C[k]);
            }
        }
    }
};

int main(int argc,char** argv) {
    for(int a=0;a<=2;++a)for(int b=0;b<=2;++b)for(int c=0;c<=2;++c)
        assert(is0((a+b+c)*ONE)==((a+b+c)%3==0));
    int lo=argc>=2?atoi(argv[1]):1,hi=argc>=3?atoi(argv[2]):22;
    // The same generator g as the standalone odd-character program.
    F g{427649,6842472};
    F u{1,0};
    unordered_set<int> used;
    int count=0;
    for(int j=0;j<7702;++j,u=u*g) {
        if(used.count(j))continue;
        int init=int(used.size());
        for(int k=j,t=0;t<11;++t,k=3*k%7702) {
            used.insert(k);used.insert((7702-k)%7702);
        }
        int m=int(used.size())-init;
        ++count;
        int n=pc(u.p|u.m);
        assert(n>=1 && n<=22);
        if(n<lo || n>hi)continue;
        if(n==1) {
            assert(u.key()==1);
            result[{0,0,1}]={69,{1,0,0}};
            total+=69;
            continue;
        }
        Solver s;
        s.prepare(u,m);
        s.solve();
        if(count%20==0 || n>=22)
            cout<<"count "<<count<<" n "<<n<<" attempts "<<attempts<<" checks "<<exams<<" total "<<total<<endl;
    }
    assert(count==352 && used.size()==7702);
    if(lo==1 && hi==22) {
        assert(attempts==26710584057ULL && exams==29307331ULL);
        assert(total==6370051986ULL && result.size()==159);
    }
    cout<<"complete "<<lo<<" "<<hi<<" attempts "<<attempts<<" checks "<<exams<<" total "<<total<<" weights "<<result.size()<<endl;
    for(auto [a,t]:result)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<" "<<t.n<<" "<<t.ex[0]<<" "<<t.ex[1]<<" "<<t.ex[2]<<endl;
    return 0;
}
