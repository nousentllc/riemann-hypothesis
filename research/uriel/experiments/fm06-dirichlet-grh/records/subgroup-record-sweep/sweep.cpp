// Scale the CRT and prime-quotient method in the companion bh_sweep.cpp.
// See README.md for the generation criterion and the on-disk format.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#include <zlib.h>

namespace fs = std::filesystem;
using Word = uint32_t;
using Wide = uint64_t;

constexpr Word block_size = 1'000'000;
constexpr Word max_modulus = 999'999'999;
constexpr Word base_limit = 5'000;
// The product of the cyclic component orders is < 2^30. Each coordinate
// consumes a prime factor of this product, counted with multiplicity.
constexpr unsigned max_coordinates = 30;

static Word power(Word a, Word exponent, Word modulus) {
    Wide value = 1;
    Wide b = a % modulus;
    while (exponent) {
        if (exponent & 1) value = value * b % modulus;
        exponent >>= 1;
        if (exponent) b = b * b % modulus;
    }
    return Word(value);
}

class FactorTable {
    // Only odd composite numbers need an entry. Their least prime factor
    // cannot exceed sqrt(max_modulus), so uint16_t is sufficient.
    std::vector<uint16_t> odd_least;
public:
    explicit FactorTable(Word max_n) : odd_least(max_n / 2 + 1) {
        for (Word p = 3; p <= max_n / p; p += 2) {
            if (odd_least[p / 2]) continue;
            for (Word n = p * p; n <= max_n; n += 2 * p) {
                auto& least = odd_least[n / 2];
                if (!least) least = uint16_t(p);
            }
        }
    }

    Word first(Word n) const {
        if (!(n & 1)) return 2;
        Word least = odd_least[n / 2];
        return least ? least : n;
    }

    template<class Action>
    void each_prime_power(Word n, Action action) const {
        while (n > 1) {
            Word p = first(n), pk = p;
            n /= p;
            while (n % p == 0) {
                n /= p;
                pk *= p;
            }
            action(p, pk);
        }
    }
};

enum class Kind { tame, principal_unit, sign, five };
struct Coordinate {
    Word ell;
    Word modulus;
    Word exponent;
    Kind kind;
    Word root = 0;

    Word image(Word a) const {
        switch (kind) {
        case Kind::tame: return power(a, exponent, modulus);
        case Kind::principal_unit: return (power(a, exponent, modulus) - 1) / ell;
        case Kind::sign: return a % 4 == 3;
        case Kind::five: return a % 8 == 3 || a % 8 == 5;
        }
        throw std::logic_error("coordinate kind");
    }

    Word evaluate(Word a, bool single) {
        Word y = image(a);
        if (kind != Kind::tame) return y;
        if (y == 1) return 0;
        if (single || ell == 2) return 1;
        if (!root) root = y;
        Wide t = 1;
        for (Word j = 0; j < ell; ++j, t = t * root % modulus) {
            if (t == y) return j;
        }
        throw std::logic_error("discrete log outside prime-order group");
    }
};

struct Quotient {
    std::array<Coordinate, max_coordinates> coords;
    std::array<std::array<Word, max_coordinates>, max_coordinates> basis;
    std::array<Word, max_coordinates> binary_basis;
    unsigned size;
    unsigned rank;
    Word pivots;

    void reset() {
        size = 0;
        rank = 0;
        pivots = 0;
    }

    bool full() const { return rank == size; }

    void add(Word a) {
        const Word ell = coords[0].ell;
        if (size == 1) {
            rank = coords[0].evaluate(a, true) != 0;
            return;
        }
        if (ell == 2) {
            Word v = 0;
            for (unsigned i = 0; i < size; ++i) v |= coords[i].evaluate(a, false) << i;
            while (v) {
                unsigned i = unsigned(__builtin_ctz(v));
                Word bit = Word(1) << i;
                if (!(pivots & bit)) {
                    binary_basis[i] = v;
                    pivots |= bit;
                    ++rank;
                    return;
                }
                v ^= binary_basis[i];
            }
            return;
        }
        std::array<Word, max_coordinates> v;
        for (unsigned i = 0; i < size; ++i) v[i] = coords[i].evaluate(a, false);
        for (unsigned i = 0; i < size; ++i) {
            if (!v[i]) continue;
            Word bit = Word(1) << i;
            if (!(pivots & bit)) {
                Word inv = power(v[i], ell - 2, ell);
                for (unsigned j = i; j < size; ++j) basis[i][j] = Word(Wide(v[j]) * inv % ell);
                pivots |= bit;
                ++rank;
                return;
            }
            Word scale = ell - v[i];
            for (unsigned j = i; j < size; ++j) {
                v[j] = Word((v[j] + Wide(scale) * basis[i][j]) % ell);
            }
        }
    }
};

class Threshold {
    // 2*3*5*7*11*13*17*19*23*29 exceeds max_modulus.
    std::array<Quotient, 9> quotients;
    unsigned quotient_count = 0;

    void append(Coordinate c) {
        unsigned i = 0;
        while (i < quotient_count && quotients[i].coords[0].ell != c.ell) ++i;
        if (i == quotient_count) {
            quotients.at(i).reset();
            ++quotient_count;
        }
        auto& q = quotients[i];
        q.coords.at(q.size) = c;
        ++q.size;
    }
public:
    Word operator()(Word n, const FactorTable& factors, const std::vector<Word>& primes) {
        quotient_count = 0;
        factors.each_prime_power(n, [&](Word p, Word pk) {
            if (p == 2) {
                if (pk >= 4) append({2, 4, 0, Kind::sign});
                if (pk >= 8) append({2, 8, 0, Kind::five});
                return;
            }
            factors.each_prime_power(p - 1, [&](Word ell, Word) {
                append({ell, p, (p - 1) / ell, Kind::tame});
            });
            if (pk > p) append({p, p * p, p - 1, Kind::principal_unit});
        });
        if (!quotient_count) throw std::logic_error("trivial group at n >= 3");
        unsigned pending = quotient_count;
        for (Word a : primes) {
            if (a >= n) break;
            if (n % a == 0) continue;
            for (unsigned i = 0; i < quotient_count; ++i) {
                auto& q = quotients[i];
                if (q.full()) continue;
                q.add(a);
                if (q.full()) --pending;
            }
            if (!pending) return a;
        }
        throw std::runtime_error("base list exhausted at n=" + std::to_string(n));
    }
};

static void write_block(const fs::path& directory, Word first, Word last,
                        const std::vector<unsigned char>& data) {
    const auto name = std::to_string(first) + "-" + std::to_string(last) + ".u16le.gz";
    const auto final = directory / name;
    const auto temporary = directory / (name + ".part");
    if (fs::exists(final)) throw std::runtime_error("refusing to overwrite " + final.string());
    gzFile stream = gzopen(temporary.c_str(), "wb1");
    if (!stream) throw std::runtime_error("could not open " + temporary.string());
    int count = gzwrite(stream, data.data(), unsigned(data.size()));
    int status = gzclose(stream);
    if (count != int(data.size()) || status != Z_OK) {
        throw std::runtime_error("write failed for " + temporary.string());
    }
    fs::rename(temporary, final);
}

int main(int argc, char** argv) {
    try {
        if (argc != 5) throw std::invalid_argument("usage: sweep FIRST LAST WORKERS OUTPUT");
        auto parse = [](const char* arg, Word minimum, Word maximum) {
            size_t used;
            auto value = std::stoull(arg, &used);
            if (arg[used] || value < minimum || value > maximum) {
                throw std::invalid_argument(std::string("out of range: ") + arg);
            }
            return Word(value);
        };
        const Word first = parse(argv[1], 3, max_modulus);
        const Word last = parse(argv[2], first, max_modulus);
        const Word workers = parse(argv[3], 1, 64);
        const fs::path out = argv[4];
        fs::create_directories(out);
        if (!fs::is_empty(out)) throw std::runtime_error("output directory must be empty");
        const auto start = std::chrono::steady_clock::now();
        const FactorTable factors(std::max(last, base_limit));
        std::vector<Word> primes;
        for (Word a = 2; a < base_limit; ++a) {
            if (factors.first(a) == a) primes.push_back(a);
        }
        const auto elapsed = [&] {
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        };
        std::cout << "factor table ready after " << elapsed() << " s" << std::endl;
        std::atomic<Word> next(first), covered(0);
        std::atomic<bool> failed(false);
        std::mutex log;
        std::vector<std::thread> threads;
        for (Word id = 0; id < workers; ++id) {
            threads.emplace_back([&] {
                try {
                    Threshold g;
                    std::vector<unsigned char> data;
                    data.reserve(2 * block_size);
                    while (!failed) {
                        Word lo = next.fetch_add(block_size);
                        if (lo > last) break;
                        Word hi = std::min(last, lo + block_size - 1);
                        data.clear();
                        Word peak = 0, peak_n = lo;
                        for (Word n = lo; n <= hi; ++n) {
                            Word value = g(n, factors, primes);
                            data.push_back(uint8_t(value));
                            data.push_back(uint8_t(value >> 8));
                            if (value > peak) {
                                peak = value;
                                peak_n = n;
                            }
                        }
                        write_block(out, lo, hi, data);
                        std::lock_guard<std::mutex> lock(log);
                        covered += hi - lo + 1;
                        std::cout << lo << ',' << hi << ',' << peak << ',' << peak_n
                                  << ',' << covered << ',' << elapsed() << std::endl;
                    }
                } catch (const std::exception& e) {
                    std::lock_guard<std::mutex> lock(log);
                    failed = true;
                    std::cerr << e.what() << std::endl;
                }
            });
        }
        for (auto& thread : threads) thread.join();
        if (failed || covered != last - first + 1) return 1;
        std::cout << "complete," << first << ',' << last << ',' << covered << ',' << elapsed() << std::endl;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
