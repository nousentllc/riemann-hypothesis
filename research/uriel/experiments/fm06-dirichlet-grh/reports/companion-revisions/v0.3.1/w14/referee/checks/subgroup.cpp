// Determine the growing subgroup as a connected component in a Cayley graph.
// This checker uses no factorizations of n, character tables, or rank witnesses.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

class Components {
    std::vector<int> parent, size;
    int root(int x) {
        while (x != parent[x]) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }
public:
    explicit Components(int n): parent(n), size(n, 1) {
        std::iota(parent.begin(), parent.end(), 0);
    }
    void merge(int a, int b) {
        a = root(a);
        b = root(b);
        if (a == b) return;
        if (size[a] < size[b]) std::swap(a, b);
        parent[b] = a;
        size[a] += size[b];
    }
    bool connected(int a, int b) { return root(a) == root(b); }
    int order() { return size[root(1)]; }
};

std::vector<int> primes_through(int limit) {
    std::vector<bool> prime(limit+1, true);
    std::vector<int> primes;
    for (int p=2; p<=limit; ++p) {
        if (!prime[p]) continue;
        primes.push_back(p);
        for (long long k=1LL*p*p; k<=limit; k+=p) prime[k] = false;
    }
    return primes;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected modulus ceiling");
    const int limit = std::stoi(argv[1]);
    if (limit < 3 || limit > 22901) throw std::runtime_error("supported ceiling 3..22901");
    const auto primes = primes_through(std::max(limit,139));
    std::cout << "n,units,h13,h139,G\n";
    for (int n=3; n<=limit; ++n) {
        std::vector<int> units;
        for (int a=1; a<n; ++a) if (std::gcd(a,n)==1) units.push_back(a);
        const int phi = static_cast<int>(units.size());
        int h13=0, h139=0, threshold=0;
        Components graph(n);
        for (int p: primes) {
            if (n%p && !graph.connected(1,p%n))
                for (int a:units) graph.merge(a, (a*p)%n);
            const int h=graph.order();
            if (!threshold && h==phi) threshold=p;
            if (p <= 13) h13=h;
            if (p <=139) h139=h;
            if (threshold) {
                if (p<13) h13=phi;
                if (p<139) h139=phi;
                break;
            }
        }
        if (!threshold || !h13 || !h139 || phi%h13 || phi%h139)
            throw std::runtime_error("incomplete group or invalid index");
        std::cout << n << ',' << phi << ',' << h13 << ',' << h139 << ',' << threshold << '\n';
    }
}
