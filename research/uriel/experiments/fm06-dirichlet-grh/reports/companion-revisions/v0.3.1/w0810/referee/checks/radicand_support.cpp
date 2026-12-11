// Exhaustive quadratic field radicands, with a necessary single-prime bound.
// Usage: radicand_support LIMIT > candidate-prefix.csv; C++17.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
const std::array<int,14> odd_primes{3,5,7,11,13,17,19,23,29,31,37,41,43,47};

int power_mod(int a, int e, int p) {
    int value=1;
    while (e) {
        if (e & 1) value=value*a%p;
        a=a*a%p;
        e/=2;
    }
    return value;
}
struct Signs {
    int p;
    std::array<std::array<bool,47>,2> negative{};
    std::array<std::array<U,47>,2> admitted{};
    explicit Signs(int prime):p(prime) {
        for (int s=0;s<2;++s) {
            for (int r=0;r<p;++r) {
                const int signed_residue=s ? (p-r)%p : r;
                negative[s][r]=power_mod(signed_residue,(p-1)/2,p)==p-1;
            }
            for (int r=0;r<p;++r)
                for (int i=0;i<64;++i)
                    if (!negative[s][(r+i)%p]) admitted[s][r] |= U(1)<<i;
        }
    }
};
std::vector<I> prime_squares(I cap) {
    std::vector<I> primes, squares;
    for (I n=2;n*n<=cap;++n) {
        bool prime=true;
        for (I p:primes) {
            if (p*p>n) break;
            if (n%p==0) { prime=false; break; }
        }
        if (prime) { primes.push_back(n); squares.push_back(n*n); }
    }
    return squares;
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const I cap=std::stoll(argv[1]);
    if (cap<3 || cap>3000000000LL) return 2;
    std::vector<Signs> signs;
    for (auto it=odd_primes.rbegin();it!=odd_primes.rend();++it) signs.emplace_back(*it);
    const auto squares=prime_squares(cap);
    std::cout<<"D,C47\n";
    // For squarefree m, D=m if m=1 (mod 4), otherwise D=4m.
    // For odd p, (D/p)=(m/p). If |m| p>cap, negative at p rules it out
    // before we form the exact cost, independently of all other symbols.
    for (I base=0;base<=cap;base+=64) {
        for (int s=0;s<2;++s) {
            U possible=0xeeeeeeeeeeeeeeeeULL;  // Remove multiples of 4, including zero.
            for (const Signs &t:signs) {
                if (base*t.p<=cap || !possible) break;
                possible &= t.admitted[s][base%t.p];
            }
            while (possible) {
                int bit=__builtin_ctzll(possible);
                possible &= possible-1;
                const I a=base+bit;
                if (a>cap) continue;
                const I m=s ? -a : a;
                const bool odd_disc=((m%4)+4)%4==1;
                const I D=odd_disc ? m : 4*m;
                I cost=std::abs(D);
                if (D==1 || cost>cap) continue;
                const int residue8=(D%8+8)%8;
                if (residue8==3 || residue8==5) cost*=2;
                for (const Signs &t:signs) {
                    if (cost>cap) break;
                    if (t.negative[s][a%t.p]) cost*=t.p;
                }
                if (cost>cap) continue;
                bool squarefree=true;
                for (I square:squares) {
                    if (square>a) break;
                    if (a%square==0) { squarefree=false; break; }
                }
                if (squarefree) std::cout<<D<<','<<cost<<'\n';
            }
        }
    }
}
