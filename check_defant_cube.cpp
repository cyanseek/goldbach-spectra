// Exact finite certificate for the largest-prime cube exclusion.
// A successful run proves the comparison for every prime p <= limit and every 0 < r < p.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using i64 = std::int64_t;

int main(int argc, char **argv) {
    constexpr i64 block = 1 << 20, padding = 1 << 14;
    const i64 limit = argc == 1 ? 1000000000LL : std::atoll(argv[1]);
    if (argc > 2 || limit < 2 || limit > 3000000000LL) return 2;
    // Every prime factor needed for the segmented sieve is below 60000.
    std::vector<int> small;
    std::vector<bool> composite(60000);
    for (int d = 2; d < 60000; ++d) {
        if (composite[d]) continue;
        small.push_back(d);
        for (i64 v = i64(d)*d; v < 60000; v += d) composite[v] = true;
    }
    i64 primes = 0, comparisons = 0, max_k = 0, max_gap = 0;
    for (i64 begin = 2; begin <= limit; begin += block) {
        const i64 end = std::min(limit, begin + block - 1);
        const i64 left = std::max<i64>(1, begin - padding), right = end + padding;
        std::vector<std::uint16_t> least(right - left + 1);
        for (const i64 d : small) {
            if (d*d > right) break;
            const i64 first = std::max(d*d, ((left+d-1)/d)*d);
            for (i64 v = first; v <= right; v += d)
                if (least[v-left] == 0) least[v-left] = std::uint16_t(d);
        }
        // A zero entry denotes one or a prime.
        std::vector<i64> ps;
        for (i64 v = begin; v <= right; ++v)
            if (least[v-left] == 0) ps.push_back(v);
        for (std::size_t i = 0; i < ps.size() && ps[i] <= end; ++i) {
            const i64 p = ps[i], square = p*p;
            if (i+1 == ps.size()) return 3;
            const i64 gap = ps[i+1] - p;
            ++primes;
            max_gap = std::max(max_gap, gap);
            // If r >= gap, use q = ps[i+1], w = p.
            for (i64 r = 1; r < std::min(gap,p); ++r) {
                bool done = false;
                for (std::size_t j = i+1; j < ps.size() && !done; ++j) {
                    const i64 q = ps[j];
                    const i64 lower = square/q + 1, upper = square/(q-r);
                    if (lower < left || upper > right) break;
                    for (i64 w = lower; w <= upper; ++w) {
                        const i64 d = least[w-left];
                        const bool rough = w == 1 || (d == 0 ? w > r : d > r);
                        if (!rough) continue;
                        if (!(p < q && square < q*w && (q-r)*w <= square)) return 4;
                        ++comparisons;
                        max_k = std::max(max_k, i64(j-i));
                        done = true;
                        break;
                    }
                }
                if (!done) {
                    std::cerr << "No certificate for p=" << p << " r=" << r << '\n';
                    return 1;
                }
            }
        }
    }
    std::cout << "limit=" << limit << " primes=" << primes
              << " comparisons=" << comparisons << " max_gap=" << max_gap
              << " max_prime_index_offset=" << max_k << '\n';
    return 0;
}
