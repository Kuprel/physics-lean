// Continue the absolute-value sequence from a recorded checkpoint.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
int main(int argc,char**argv) {
    using I=std::int64_t;
    if(argc!=4)return 2;
    I t=std::stoll(argv[1]), u=std::stoll(argv[2]), cap=std::stoll(argv[3]);
    if(t<0||t>=cap||cap>(I(1)<<60)||u<0||u>t||(t-u)%2!=0)return 2;
    for(I j=t+1;j<=cap;++j) {
        u=std::abs(2*u-j);
        if(u<=1)std::cout<<j<<" "<<u<<std::endl;
    }
    std::cout<<"cutoff "<<cap<<" final "<<u<<std::endl;
}
