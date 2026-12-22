// Integer check of a finite sufficient condition for Erdos 261(ii).
// Input N  tests every residual 1,...,N just after index N.
// Input cap sets the final allowed index. Zero is absorbing.
// Examples: c++ -std=c++17 -O3 verify.cpp -o verify
//           ./verify 1000000000 35000000000
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using num = uint64_t;
static constexpr size_t batch = 4096;
static constexpr num stride = 256;
static inline num next_rem(num x, num j) {
    // x < j, hence 2*x mod j needs at most one subtraction.
    return 2*x < j ? 2*x : 2*x-j;
}
static void move_forward(num *s, size_t n, num begin, num end) {
    for (size_t start=0;start<n;start+=batch) {
        const size_t stop=min(n,start+batch);
        for (num j=begin+1;j<=end;j++)
            for (size_t i=start;i<stop;++i) s[i]=next_rem(s[i],j);
    }
}
int main(int argc,char **argv) {
    if(argc!=3){cerr<<"usage: verify N cap\n";return 2;}
    const num N=stoull(argv[1]), cap=stoull(argv[2]);
    if(N<2||N>2000000000ULL||cap<N+stride||cap>(1ULL<<60))return 2;
    const auto start=chrono::steady_clock::now();
    vector<num> states;
    vector<num> marks((N+stride)/64+1);
    auto insert=[&](num x) {
        if(!x)return;
        num &m=marks.at(x/64);
        const num bit=num(1)<<(x%64);
        if(!(m&bit)){states.push_back(x); m|=bit;}
    };
    states.reserve(size_t(N/50+64));
    num scratch[batch];
    num t=N+stride;
    for(num lo=1;lo<=N;lo+=batch){
        const size_t len=min<num>(batch,N+1-lo);
        for(size_t i=0;i<len;++i)scratch[i]=lo+i;
        move_forward(scratch,len,N,t);
        for(size_t i=0;i<len;++i)insert(scratch[i]);
    }
    auto report=[&]() {
        const double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        cout<<"index "<<t<<" remaining "<<states.size();
        if(states.size()<=8)for(num x:states)cout<<" "<<x;
        cout<<fixed<<setprecision(2)<<" elapsed "<<seconds<<" s"<<endl;
    };
    report();
    size_t prev=states.size();
    num end=0;
    while(!states.empty() && t<cap) {
        // Save a last nonempty checkpoint to locate the final hit exactly.
        const num step=states.size()<=8?min<num>(cap-t,1048576):
                          min<num>(cap-t, max<num>(8,(t-N)/8));
        const num newtime=t+step;
        if(states.size()==1) {
            num x=states[0];
            for(num j=t+1;j<=newtime;++j){
                x=next_rem(x,j);
                if(x==0){end=j;break;}
            }
            if(x)states[0]=x;else states.clear();
        } else if(states.size()<=8) {
            vector<num>().swap(marks);
            for(num j=t+1;j<=newtime;++j) {
                size_t cnt=0;
                for(size_t i=0;i<states.size();++i) {
                    const num x=next_rem(states[i],j);
                    if(x) states[cnt++]=x;
                }
                states.resize(cnt);
                if(!cnt){end=j;break;}
            }
            sort(states.begin(),states.end());
            states.erase(unique(states.begin(),states.end()),states.end());
        } else {
            move_forward(states.data(),states.size(),t,newtime);
            if(states.size()>15000 && newtime<=2200000000ULL) {
                marks.assign(newtime/64+1,0);
                size_t count=0;
                for(num x:states)if(x){
                    num &m=marks.at(x/64);
                    const num bit=num(1)<<(x%64);
                    if(!(m&bit)){states[count++]=x; m|=bit;}
                }
                states.resize(count);
            } else {
                sort(states.begin(),states.end());
                states.erase(unique(states.begin(),states.end()),states.end());
                if(!states.empty()&&!states.front())states.erase(states.begin());
            }
        }
        t=end?end:newtime;
        if(states.size()*2<=prev||(states.size()<prev&&states.size()<=8)||t==cap){
           report();prev=states.size();
        }
    }
    if(!states.empty()){cout<<"INCONCLUSIVE "<<N<<" cap "<<cap<<endl;return 1;}
    cout<<"PASS N="<<N<<" upper_bound_on_last_index="<<t<<endl;
}
