// Exact return times for the x=1 orbit from Erdos #261(iii).
// Usage: c++ -O3 -std=c++17 returns.cpp -o returns && ./returns 100000000000
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    using I=std::int64_t;
    const I limit=std::stoll(argv[1]);
    if(limit<1 || limit>(I(1)<<60))return 2;
    I u=0, z=1, o=0;
    std::cout << "time value\n0 0\n";
    for (I i=1; i<=limit; ++i) {
        u=std::abs(2*u-i);
        if(u<=1) {
           std::cout << i << " " << u << std::endl;
           z+=u==0;
           o+=u==1;
        }
    }
    std::cout<<"cutoff "<<limit<<" final "<<u<<" zeros "<<z<<" ones "<<o<<std::endl;
}
