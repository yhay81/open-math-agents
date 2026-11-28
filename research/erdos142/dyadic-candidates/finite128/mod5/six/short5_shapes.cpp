#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
using Patterns = std::vector<Mask>;
using Board = std::array<Mask, 5>;
constexpr int N = 128;

int width(int residue) { return (N - 1 - residue) / 5 + 1; }
bool free5(Mask x, int n) {
  for (int d = 1; 4 * d < n; ++d)
    if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
      return false;
  return true;
}

Patterns make_patterns(int n, int wanted) {
  Patterns result;
  const Mask all = (Mask(1) << n) - 1;
  // Gosper's successor visits all hole masks of this cardinality.
  for (Mask holes = (Mask(1) << (n - wanted)) - 1; holes <= all;) {
    const Mask choice = all ^ holes;
    if (free5(choice, n))
      result.push_back(choice);
    const Mask last = holes & -holes;
    const Mask risen = holes + last;
    holes = risen | (((risen ^ holes) >> 2) / last);
  }
  return result;
}

struct Cross {
  std::array<Mask, 4> dense;
  int sparse_position;
};
struct Test {
  const std::array<std::array<Patterns, 20>, 2> &tables;
  std::int64_t triples = 0;

  bool exists(int sparse, const std::array<int, 5> &sizes, int sparse_count) {
    std::vector<int> order;
    for (int r = 0; r < 5; ++r)
      if (r != sparse)
        order.push_back(r);
    auto domain = [&](int r) -> const Patterns & {
      return tables[width(r) - 25][sizes[r]];
    };
    std::sort(order.begin(), order.end(), [&](int a, int b) {
      return domain(a).size() < domain(b).size();
    });
    const auto &d0 = domain(order[0]), &d1 = domain(order[1]),
               &d2 = domain(order[2]), &d3 = domain(order[3]);
    std::vector<Cross> crosses;
    for (int d = 1; 4 * d < N; ++d)
      if (d % 5)
        for (int a = 0; a + 4 * d < N; ++a) {
          std::array<int, 5> loc{};
          for (int t = 0; t < 5; ++t) {
            int x = a + t * d;
            loc[x % 5] = x / 5;
          }
          Cross e{};
          e.sparse_position = loc[sparse];
          for (int j = 0; j < 4; ++j)
            e.dense[j] = Mask(1) << loc[order[j]];
          crosses.push_back(e);
        }
    const int holes = width(order[3]) - sizes[order[3]];
    const int sparse_width = width(sparse);
    // The cache stores just yes/no for the last class under a set of forbidden
    // slots.
    std::vector<std::uint8_t> cache(Mask(1) << width(order[3]), 0);
    auto last_possible = [&](Mask blocked) {
      auto &status = cache[blocked];
      if (!status) {
        status = 1;
        for (Mask p : d3)
          if (!(p & blocked)) {
            status = 2;
            break;
          }
      }
      return status == 2;
    };
    for (Mask a : d0)
      for (Mask b : d1) {
        // For the third class, seven four-bit blocks cover all 26 slots.
        // Each lookup gives the fourth-class exclusions for every sparse slot.
        std::array<std::array<std::array<Mask, 32>, 16>, 7> lookup{};
        for (const auto &e : crosses)
          if ((a & e.dense[0]) && (b & e.dense[1])) {
            const int k = std::countr_zero(e.dense[2]);
            lookup[k / 4][1u << (k % 4)][e.sparse_position] |= e.dense[3];
          }
        for (auto &block : lookup)
          for (unsigned m = 1; m < 16; ++m) {
            const unsigned low = m & -m;
            if (m == low)
              continue;
            for (int y = 0; y < 32; ++y)
              block[m][y] = block[low][y] | block[m ^ low][y];
          }
        for (Mask c : d2) {
          ++triples;
          std::array<Mask, 32> exclusions{};
          for (int j = 0; j < 7; ++j) {
            const auto &row = lookup[j][(c >> (4 * j)) & 15];
            for (int y = 0; y < 32; ++y)
              exclusions[y] |= row[y];
          }
          std::array<int, 26> eligible{};
          int count = 0;
          for (int y = 0; y < sparse_width; ++y)
            if (std::popcount(exclusions[y]) <= holes)
              eligible[count++] = y;
          if (count < sparse_count)
            continue;
          auto select = [&](auto &self, int start, int left, Mask blocked,
                            Mask chosen) -> bool {
            if (!left)
              return free5(chosen, sparse_width) && last_possible(blocked);
            for (int i = start; i + left <= count; ++i) {
              const Mask next = blocked | exclusions[eligible[i]];
              if (std::popcount(next) <= holes &&
                  self(self, i + 1, left - 1, next,
                       chosen | (Mask(1) << eligible[i])))
                return true;
            }
            return false;
          };
          if (select(select, 0, sparse_count, 0, 0))
            return true;
        }
      }
    return false;
  }
};
int main() {
  std::array<std::array<Patterns, 20>, 2> tables;
  for (int n : {25, 26})
    for (int k = 15; k <= 19; ++k) {
      tables[n - 25][k] = make_patterns(n, k);
      std::cout << "width " << n << " size " << k << " masks "
                << tables[n - 25][k].size() << '\n';
      if (k == 19 && !tables[n - 25][k].empty())
        throw std::runtime_error("unexpected local rank");
    }
  Test test{tables};
  const std::array<int, 5> maximal = {18, 18, 18, 18, 18};
  // The 127-point benchmark embeds in 128 with one sparse class and four full
  // classes.
  if (!test.exists(2, maximal, 1))
    throw std::runtime_error("positive control was lost");
  test.triples = 0;
  int cases = 0;
  for (int sparse : {3})
    for (int n = 5; n <= 5; ++n) {
      auto sizes = maximal;
      auto assign = [&](auto &self, int r, int deficit) -> void {
        if (r == 5) {
          if (deficit)
            return;
          if (sizes[4] == 16 || (sizes[4] == 17 && std::min({sizes[0], sizes[1],
                                                             sizes[2]}) == 17))
            return;
          if (test.exists(sparse, sizes, n))
            throw std::runtime_error("74-point witness found");
          ++cases;
          std::cout << "case " << cases << " sizes " << sizes[0] << ","
                    << sizes[1] << "," << sizes[2] << ",5," << sizes[4]
                    << " triples " << test.triples << std::endl;
          return;
        }
        if (r == sparse) {
          self(self, r + 1, deficit);
          return;
        }
        for (int j = 0; j <= deficit; ++j) {
          sizes[r] = 18 - j;
          self(self, r + 1, deficit - j);
        }
        sizes[r] = 18;
      };
      assign(assign, 0, n - 2);
      std::cout << "exhausted sparse " << sparse << " size " << n
                << " cases so far " << cases << std::endl;
    }
  if (cases != 14)
    throw std::runtime_error("coverage count changed");
  std::cout << cases << " cases, " << test.triples
            << " dense triples, zero completions\n";
}
