// Read the exact 64-bit implementation and test full-range factorization independently.
#define main production_main
#include "odd_obstruction64.cpp"
#undef main
#include <random>
int main(){Sieve s(10000000000ULL);std::mt19937_64 rng(20261209);Work w(s);std::vector<uint16_t>seg;
std::vector<U> ns={3,4,1000000000ULL,3356929784ULL,4294967295ULL,4294967296ULL,4294967297ULL,4999999999ULL,5000000000ULL,5000000001ULL,5000000002ULL,5000000003ULL,9999999999ULL,10000000000ULL};
for(unsigned i=0;i<2048;++i)ns.push_back(3+rng()%9999999998ULL);
for(U n:ns){U lo=n|1;if(n>s.cap&&(n&1))s.segment(lo,lo,seg);else seg.clear();w.factor(n,lo,seg);std::cout<<n;for(unsigned j=0;j<w.nf;++j)std::cout<<','<<w.fac[j]<<':'<<w.ex[j];std::cout<<'\n';}}
