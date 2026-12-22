// A check on the folded orbit using the unreflected, strictly positive residual.
// Choose digit one whenever it leaves a positive remainder.
#include <cstdint>
#include <iostream>
#include <string>
int main(int argc,char**argv) {
    using U=std::uint64_t;
    if(argc!=2)return 2;
    U limit=std::stoull(argv[1]), r=1, z=1, o=0;
    if(limit==0||limit>(U(1)<<60))return 2;
    std::cout << "time value\n0 0\n";
    for(U j=1;j<=limit;++j) {
        U y=2*r;
        r= y>j ? y-j : y;
        if(2*r>=j+1 && 2*r<=j+3) {
            bool center=2*r==j+2;
            z+=center; o+=!center;
            std::cout<<j<<" "<<!center<<std::endl;
        }
    }
    U u=2*r>=limit+2?2*r-(limit+2):(limit+2)-2*r;
    std::cout<<"cutoff "<<limit<<" final "<<u<<" zeros "<<z<<" ones "<<o<<std::endl;
}
