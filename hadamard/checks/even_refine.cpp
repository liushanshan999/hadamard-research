// Exact support and sign search for the symmetric C43 projection, at one
// fixed y=0 nontrivial half-character per table.  Input from even_refine.py.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
#endif

using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;
constexpr int N=43;
const int reps[21] = {1,6,36,2,12,29,3,18,22,4,24,15,5,30,8,9,11,23,10,17,16};

int pop(u64 x) {
#ifdef _MSC_VER
    return int(__popcnt64(x));
#else
    return __builtin_popcountll(x);
#endif
}

int bit(u64 x) {
#ifdef _MSC_VER
    unsigned long k;
    _BitScanReverse64(&k,x);
    return int(k);
#else
    return 63-__builtin_clzll(x);
#endif
}

struct Row {
    int a[N],c,total;
};
struct Col {
    u32 value;
    u64 mask;
};
struct Orb {
    int index;
    u64 col[3];
};
struct Pair {
    int index;
    int cost[3];
    Col reduced[3];
};
struct Hit {
    int t[84];
};

struct Search {
    Row data[4];
    int id,center;
    u32 columns[84];
    u64 target;
    int nOne,nBoth;
    Orb single[28],both[28];
    u64 first[64]{},representation[64]{};
    vector<u64> kernel{0};
    u64 total=0,budgeted=0,passed=0,mod64=0;
    vector<Hit> hits;
    bool reverseOrder=false;
    int n,p;
    int pos[56],cost[56],positive[56];
    Pair pairs[28];
    int picked[28],numPicked;
    Col pivot[25];
    u64 basis[56],oneCost,twoCost;
    int dim;
    int original[4];
    u64 rowMask[4];

    void read() {
        cin >> id;
        center=4;
        for (auto &row:data) {
            for (auto &v:row.a) cin >> v;
            cin >> row.c >> row.total;
            center+=2*row.a[0]*row.c+3*row.c*row.c;
        }
        assert(center%4==0);
        center/=4;
        cin >> nOne >> nBoth >> target;
        for (int j=0;j<nOne+nBoth;++j) {
            auto &o=(j<nOne?single[j]:both[j-nOne]);
            cin >> o.index >> o.col[0] >> o.col[1] >> o.col[2];
            assert(o.index>=0 && o.index<84 && o.index%3==0);
            assert(o.col[0]==0);
        }
        assert(cin && nBoth<=28);
        for (int j=0;j<nBoth;++j) for (int l=1;l<=2;++l) {
            u64 w=both[j].col[l],m=1ULL<<(2*j+l-1);
            while (w && first[bit(w)]) {
                m^=representation[bit(w)];
                w^=first[bit(w)];
            }
            if (w) {
                first[bit(w)]=w;
                representation[bit(w)]=m;
            } else {
                int sz=int(kernel.size());
                for (int k=0;k<sz;++k) kernel.push_back(kernel[k]^m);
            }
        }
        for (int j=0;j<84;++j) {
            int i=j/21,k=reps[j%21];
            auto &r=data[i];
            u32 v=1U<<(21+i);
            for (int h=0;h<21;++h) {
                int x=reps[h];
                v|=u32((r.a[(x+k)%N]+r.a[(x-k+N)%N])&1)<<h;
            }
            columns[j]=v;
        }
    }

    Col reduce(u32 v,u64 m=0) {
        while (v && pivot[bit(v)].value) {
            const auto &c=pivot[bit(v)];
            m^=c.mask;
            v^=c.value;
        }
        return {v,m};
    }

    void inspect(u64 m,int count) {
        int t[84]{};
        for (int j=0;j<n;++j) t[pos[j]]=(positive[j]^((m>>j)&1))?1:-1;
        for (int j=0;j<count;++j) t[abs(picked[j])-1]=(picked[j]>0?2:-2);
        int z[4][43]{};
        int value=0;
        for (int i=0;i<4;++i) {
            auto &r=data[i];
            z[i][0]=r.a[0]+4*r.c;
            int s=0;
            value+=z[i][0]*z[i][0];
            for (int j=0;j<21;++j) {
                int k=reps[j];
                s+=t[i*21+j];
                z[i][k]=z[i][N-k]=r.a[k]+4*t[i*21+j];
                value+=2*z[i][k]*z[i][k];
            }
            assert(s==r.total);
        }
        assert(value==863-20);
        ++passed;
        Hit hit{};
        bool divisible=true;
        for (int j=0;j<21;++j) {
            int h=reps[j],err=20;
            for (auto &r:z) {
                for (int k=0;k<h;++k) err+=r[k]*r[N+k-h];
                for (int k=h;k<43;++k) err+=r[k]*r[k-h];
            }
            assert(err%32==0);
            if (err%64) divisible=false;
        }
        if (divisible) ++mod64;
        copy(t,t+84,hit.t);
        hits.push_back(hit);
    }

    void signPairs(int d,int remaining,u64 m,int sums[4]) {
        if (d==numPicked) {
            if (remaining!=0 || sums[0] || sums[1] || sums[2] || sums[3]) return;
            inspect(m,numPicked);
            return;
        }
        int index=abs(picked[d])-1;
        int i=index/21,x=data[i].a[reps[index%21]];
        for (int s:{-1,1}) {
            int extra=abs(x)+s*x;
            if (extra>remaining) continue;
            sums[i]+=2*s;
            picked[d]=(index+1)*s;
            signPairs(d+1,remaining-extra,m,sums);
            sums[i]-=2*s;
        }
    }

    void signSingles(int j,u64 m,int remaining) {
        if (j>0) {
            // Each basis vector has a unique dependent bit.  The unvisited
            // vectors never change that bit, so a paid choice is permanent.
            --j;
            signSingles(j,m,remaining);
            u64 b=basis[j];
            int k=bit(b);
            if (remaining>=cost[k]) signSingles(j,m^b,remaining-cost[k]);
            return;
        }
        int left=remaining-pop(m&oneCost)-2*pop(m&twoCost);
        if (left<0) return;
        int sums[4];
        // Every nonzero a selected with its minimizing sign contributes
        // either +1 or -1. Zero entries are handled by the same sign bit.
        for (int i=0;i<4;++i) {
            int sum=original[i];
            u64 v=m&rowMask[i];
            while (v) {
                int k=bit(v);
                sum+=(positive[k]?-2:2);
                v^=1ULL<<k;
            }
            if (abs(sum)>2*numPicked) return;
            sums[i]=sum;
        }
        signPairs(0,left,m,sums);
    }

    void choose(int start,int remaining,u32 v,u64 m) {
        if (!v) signSingles(dim,m,remaining);
        if (remaining<2) return;
        for (int j=start;j<p;++j) {
            const auto &r=pairs[j];
            for (int k=0;k<3;++k) {
                if (r.cost[k]>remaining) continue;
                auto &c=r.reduced[k];
                picked[numPicked++]=r.index+k+1;
                auto w=reduce(v^c.value,m^c.mask);
                choose(j+1,remaining-r.cost[k],w.value,w.mask);
                --numPicked;
            }
        }
    }

    void searchSigns(int room) {
        // Start from the sign minimizing the norm of the C43 projection.
        fill(pivot,pivot+25,Col{});
        dim=0;
        oneCost=twoCost=0;
        fill(rowMask,rowMask+4,0);
        int z[4][43];
        for (int i=0;i<4;++i) {
            copy(data[i].a,data[i].a+N,z[i]);
            z[i][0]+=4*data[i].c;
            original[i]=-data[i].total;
        }
        sort(pos,pos+n,[&](int a,int b) {
            int x=abs(data[a/21].a[reps[a%21]]),y=abs(data[b/21].a[reps[b%21]]);
            return x==y ? (reverseOrder ? a>b : a<b) : x<y;
        });
        for (int j=0;j<n;++j) {
            int idx=pos[j],i=idx/21,k=reps[idx%21];
            int x=data[i].a[k],s=x>0 || (!x && reverseOrder) ? -1 : 1;
            cost[j]=abs(x);
            positive[j]=s>0;
            original[i]+=s;
            z[i][k]+=4*s;
            z[i][N-k]+=4*s;
            u64 m=1ULL<<j;
            rowMask[i]|=m;
            auto c=reduce(columns[idx],m);
            if (c.value) {
                pivot[bit(c.value)]=c;
                if (cost[j]==1) oneCost|=m;
                if (cost[j]==2) twoCost|=m;
            } else basis[dim++]=c.mask;
        }
        u32 v=0;
        for (int i=0;i<4;++i) {
            assert(original[i]%2==0);
            v|=u32((original[i]/2)&1)<<(21+i);
        }
        for (int j=0;j<21;++j) {
            int h=reps[j],err=20;
            for (auto &r:z) {
                for (int k=0;k<h;++k) err+=r[k]*r[N+k-h];
                for (int k=h;k<N;++k) err+=r[k]*r[k-h];
            }
            assert(err%16==0);
            v|=u32((err/16)&1)<<j;
        }
        for (int j=0;j<p;++j) {
            auto &r=pairs[j];
            for (int k=0;k<3;++k) {
                int idx=r.index+k;
                r.reduced[k]=reduce(columns[idx]);
                r.cost[k]=4-abs(data[idx/21].a[reps[idx%21]]);
            }
        }
        auto b=reduce(v);
        numPicked=0;
        choose(0,room,b.value,b.mask);
    }

    void enumerate(int j,u64 v) {
        if (j<nOne) {
            for (int k=0;k<3;++k) {
                pos[j]=single[j].index+(k+2)%3;
                enumerate(j+1,v^single[j].col[k]);
            }
            return;
        }
        u64 m=0;
        while (v) {
            int k=bit(v);
            if (!first[k]) return;
            v^=first[k];
            m^=representation[k];
        }
        int fixed[28];
        copy(pos,pos+nOne,fixed);
        for (u64 b:kernel) {
            ++total;
            copy(fixed,fixed+nOne,pos);
            n=nOne; p=0;
            u64 code=b^m;
            for (int l=0;l<nBoth;++l) {
                int k=int(code&3),index=both[l].index;
                code>>=2;
                if (!k) pairs[p++].index=index;
                else {
                    pos[n++]=index+(k==2);
                    pos[n++]=index+(k==3?1:2);
                }
            }
            int room=2*p-n-center;
            for (int l=0;l<n;++l) room+=abs(data[pos[l]/21].a[reps[pos[l]%21]]);
            if (room<0 || room%2) continue;
            ++budgeted;
            searchSigns(room/2);
        }
        copy(fixed,fixed+nOne,pos);
    }

    void run() {
        enumerate(0,target);
        assert(passed==hits.size());
        cout<<id<<" "<<total<<" "<<budgeted<<" "<<passed<<" "<<mod64<<'\n';
        for (auto &h:hits) {
            for (int x:h.t) cout<<char('2'+x);
            cout<<'\n';
        }
        cout<<flush;
    }
};

int main(int argc,char**) {
    int cases;
    cin>>cases;
    while (cases--) {
        Search s{};
        s.reverseOrder=argc>1;
        s.read();
        s.run();
    }
}
