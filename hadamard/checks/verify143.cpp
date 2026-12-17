#define BATCH143_TEST
#include "batch143.cpp"
#include <random>
int main(){
    cells();init_weights();mt19937 g(143);
    U total=0;
    for(int n=0;n<600;n++){
        Choice w{};
        for(int i=0;i<4;++i){
            for(int j=0;j<5;++j){
                int z=g()%12;
                w.support[i][j]=(z<10);
                w.u[i][j]=(z<10?1:z==10?0:2)*(g()&1?1:-1);
                w.phase[i]+=(j?3:1)*w.support[i][j]*(g()&1?1:-1);
            }
        }
        for(int k=0;k<4;++k)for(int j=0;j<5;++j){
            int x=0;
            for(int i=0;i<4;++i)x+=coeff[k][i]*w.u[i][j];
            w.u_corr[k]+=(j?3:1)*x*x;
        }
        vector<Choice> one={w};
        auto h=collect(one);
        for(auto& v:lifts(w)){
            ++total;
            U x=fingerprint(v.re);
            U y=fingerprint(v.im);
            auto& a=imag(h,x);
            assert(binary_search(a.begin(),a.end(),min(y,-y)));
        }
        Set opposite;
        for(auto x:h.re){
            opposite.re.push_back(-x);
            opposite.im[-x]=imag(h,x);
        }
        Tally t{};
        assert(potential({&h,&h,&opposite,&opposite},t));
    }
    cout<<total<<endl;
}
