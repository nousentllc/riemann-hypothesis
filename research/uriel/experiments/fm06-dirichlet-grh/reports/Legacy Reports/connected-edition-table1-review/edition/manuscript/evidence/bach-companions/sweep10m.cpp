// For each prime ell dividing the group order, test generation of U / U^ell.
// Every quotient here is a product of prime fields of order ell.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;

static int power_mod(int x, int e, int m) {
    int64_t b = x % m, r = 1;
    while (e) {
        if (e & 1) r = r * b % m;
        b = b * b % m;
        e >>= 1;
    }
    return int(r);
}

struct FactorTable {
    vector<int> least, primes;
    explicit FactorTable(int max_n) : least(max_n + 1) {
        for (int i = 2; i <= max_n; ++i) {
            if (!least[i]) {
                least[i] = i;
                primes.push_back(i);
            }
            for (int p : primes) {
                if (p > least[i] || p > max_n / i) break;
                least[i * p] = p;
            }
        }
    }
    vector<pair<int,int>> prime_powers(int n) const {
        vector<pair<int,int>> result;
        while (n > 1) {
            int p = least.at(n), m = 1;
            do { m *= p; n /= p; } while (n % p == 0);
            result.emplace_back(p, m);
        }
        return result;
    }
};

enum class Kind { odd_prime_power, sign, five };
struct Coordinate {
    int modulus, exponent, root = 0;
    Kind kind;
    // For a shared character prime, map roots of unity to field coordinates.
    // A first nonidentity image generates the entire cyclic order-ell group.
    map<int,int> logarithms;

    int evaluate(int a, int ell, bool single) {
        if (kind == Kind::sign) return int(a % 4 == 3);
        if (kind == Kind::five) {
            int normalized = (a % 4 == 3 ? -a : a);
            return int(((normalized % 8 + 8) % 8) == 5);
        }
        int residue = power_mod(a, exponent, modulus);
        if (residue == 1) return 0;
        if (single || ell == 2) return 1;
        if (!root) {
            root = residue;
            int v = 1;
            for (int j = 0; j < ell; ++j) {
                logarithms[v] = j;
                v = int(int64_t(v) * root % modulus);
            }
            if (v != 1 || int(logarithms.size()) != ell) throw runtime_error("root order");
        }
        return logarithms.at(residue);
    }
};

struct Quotient {
    int ell, rank = 0;
    vector<Coordinate> coords;
    vector<vector<int>> basis;

    bool full() const { return rank == int(coords.size()); }
    void add(int a) {
        const size_t d = coords.size();
        if (d == 1) {
            if (coords[0].evaluate(a, ell, true)) rank = 1;
            return;
        }
        if (basis.empty()) basis.resize(d);
        vector<int> v;
        for (auto& c : coords) v.push_back(c.evaluate(a, ell, false));
        for (size_t j = 0; j < d; ++j) {
            if (!v[j]) continue;
            if (basis[j].empty()) {
                int inv = power_mod(v[j], ell-2, ell);
                for (size_t k = j; k < d; ++k) v[k] = int(int64_t(v[k])*inv % ell);
                basis[j] = std::move(v);
                ++rank;
                return;
            }
            int pivot = v[j];
            for (size_t k = j; k < d; ++k) {
                v[k] = int((v[k] - int64_t(pivot)*basis[j][k]) % ell);
                if (v[k] < 0) v[k] += ell;
            }
        }
    }
};

static int first_threshold(int n, const FactorTable& tab) {
    map<int,Quotient> quotients;
    auto append = [&](int ell, int m, int e, Kind kind) {
        auto& q = quotients[ell];
        q.ell = ell;
        q.coords.push_back({m, e, 0, kind, {}});
    };
    for (auto [p,m] : tab.prime_powers(n)) {
        if (p == 2) {
            if (m >= 4) append(2,m,0,Kind::sign);
            if (m >= 8) append(2,m,0,Kind::five);
        } else {
            int order = (m / p) * (p-1);
            for (auto factor : tab.prime_powers(order))
                append(factor.first, m, order/factor.first, Kind::odd_prime_power);
        }
    }
    for (int a : tab.primes) {
        if (a >= n) break;
        if (n % a == 0) continue;
        bool all_full = true;
        for (auto& entry : quotients) {
            auto& q = entry.second;
            if (!q.full()) q.add(a);
            all_full = all_full && q.full();
        }
        if (all_full) return a;
    }
    throw runtime_error("units failed to generate for n=" + to_string(n));
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int limit = stoi(argv[1]);
    if (limit < 3 || limit > 10000000) throw runtime_error("implemented scan range: 3..10000000");
    FactorTable tab(limit);
    ofstream all(argv[2]);
    all.exceptions(ios::failbit | ios::badbit);
    all << "n,G\n";
    int best = 0;
    for (int n = 3; n <= limit; ++n) {
        int g = first_threshold(n,tab);
        all << n << ',' << g << '\n';
        if (g > best) {
            best = g;
            cout << n << ',' << g << endl;
        }
    }
}
