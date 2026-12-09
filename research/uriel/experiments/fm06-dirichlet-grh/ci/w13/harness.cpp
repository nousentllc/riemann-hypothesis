// Compile the exact W04 implementation with a renamed main.
#define main fm06_archived_main
#include "odd_harmonic.cpp"
#undef main

int main(int argc,char**argv) {
    if (argc != 2) return 2;
    U cap=std::stoull(argv[1]);
    Sieve sieve(cap,cap);
    Work w(sieve);
    w.cache.reset(3,cap);
    U n,l,last=0,status=0;
    while (std::cin>>n>>l) {
        if (n<3 || n>cap || l<3) return 3;
        if(n!=last) {
            U tests=0,badell=0;
            status=w.check(n,tests,badell);
            w.factor(n); // check may return before factoring n
            last=n;
        }
        std::cout<<n<<','<<l<<','<<unsigned(w.full(n,l))<<','<<status<<'\n';
    }
    return std::cin.eof()?0:4;
}
