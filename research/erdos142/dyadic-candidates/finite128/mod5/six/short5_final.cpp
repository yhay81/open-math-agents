#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
using Patterns = std::vector<Mask>;
using Board = std::array<Mask, 5>;
constexpr int N = 128;
std::uint64_t total_pairs = 0, pruned_pairs = 0;
bool emit_witness = false;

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
    auto cores = [](int width, const Patterns &ds) {
      const Mask all = (Mask(1) << width) - 1;
      std::vector<Mask> out(all + 1, ~Mask(0));
      for (Mask m : ds) {
        Mask no = all ^ m;
        for (Mask f = no;; f = (f - 1) & no) {
          out[f] &= m;
          if (!f)
            break;
        }
      }
      return out;
    };
    auto cc = cores(width(order[2]), d2);
    std::vector<Mask> alternative;
    if (width(order[3]) != width(order[2]) ||
        sizes[order[3]] != sizes[order[2]])
      alternative = cores(width(order[3]), d3);
    const auto &dc = alternative.empty() ? cc : alternative;
    auto arc = [&](const std::array<Mask, 26> &g) {
      std::array<Mask, 26> gt{};
      Mask forbidC = 0, forbidD = 0;
      for (int i = 0; i < width(order[2]); i++) {
        if (dc[g[i]] == ~Mask(0))
          forbidC |= Mask(1) << i;
        for (Mask v = g[i]; v; v &= v - 1)
          gt[std::countr_zero(v)] |= Mask(1) << i;
      }
      for (int j = 0; j < width(order[3]); j++)
        if (cc[gt[j]] == ~Mask(0))
          forbidD |= Mask(1) << j;
      for (int q = 0; q < 4; q++) {
        Mask mc = cc[forbidC], md = dc[forbidD];
        if (mc == ~Mask(0) || md == ~Mask(0))
          return false;
        Mask oldC = forbidC, oldD = forbidD;
        for (Mask v = mc; v; v &= v - 1)
          forbidD |= g[std::countr_zero(v)];
        for (Mask v = md; v; v &= v - 1)
          forbidC |= gt[std::countr_zero(v)];
        if (forbidD)
          for (int i = 0; i < width(order[2]); i++)
            if (dc[forbidD | g[i]] == ~Mask(0))
              forbidC |= Mask(1) << i;
        if (forbidC)
          for (int j = 0; j < width(order[3]); j++)
            if (cc[forbidC | gt[j]] == ~Mask(0))
              forbidD |= Mask(1) << j;
        if (forbidC == oldC && forbidD == oldD)
          return true;
      }
      return cc[forbidC] != ~Mask(0) && dc[forbidD] != ~Mask(0);
    };
    auto sparse_possible = [&](Mask a, Mask b) -> bool {
      std::array<std::array<Mask, 26>, 26> maps{};
      for (auto e : crosses)
        if ((a & e.dense[0]) && (b & e.dense[1]))
          maps[e.sparse_position][std::countr_zero(e.dense[2])] |= e.dense[3];
      std::array<int, 26> ord{};
      for (int i = 0; i < sparse_width; i++)
        ord[i] = i;
      std::sort(ord.begin(), ord.begin() + sparse_width, [&](int u, int v) {
        int a = 0, b = 0;
        for (int j = 0; j < 26; j++) {
          a += std::popcount(maps[u][j]);
          b += std::popcount(maps[v][j]);
        }
        return a > b;
      });
      using G = std::array<Mask, 26>;
      int hc = width(order[2]) - sizes[order[2]], nt = 0;
      auto dfs = [&](auto &self, int pos, int left, const G &g) -> bool {
        if (!left)
          return true;
        for (int i = pos; i + left <= sparse_width; i++) {
          if (++nt > 7000)
            return true;
          G v{};
          for (int j = 0; j < 26; j++)
            v[j] = g[j] | maps[ord[i]][j];
          if (left <= 4) {
            int k = 0;
            Mask seen = 0;
            for (auto row : v) {
              Mask av = row & ~seen;
              if (av) {
                seen |= av & -av;
                ++k;
              }
            }
            if (k > hc + holes)
              continue;
            k = 0;
            seen = 0;
            for (auto it = v.rbegin(); it != v.rend(); it++) {
              Mask av = *it & ~seen;
              if (av) {
                seen |= Mask(1) << (31 - std::countl_zero(av));
                ++k;
              }
            }
            if (k > hc + holes)
              continue;
            if (left <= 3) {
              std::array<int, 26> mate;
              mate.fill(-1);
              k = 0;
              for (int j = 0; j < 26; j++) {
                Mask visited = 0;
                auto aug = [&](auto &f, int row) -> bool {
                  for (Mask rr = v[row] & ~visited; rr; rr &= rr - 1) {
                    Mask bb = rr & -rr;
                    if (visited & bb)
                      continue;
                    visited |= bb;
                    int y = std::countr_zero(bb);
                    if (mate[y] < 0 || f(f, mate[y])) {
                      mate[y] = row;
                      return true;
                    }
                  }
                  return false;
                };
                if (aug(aug, j) && ++k > hc + holes)
                  break;
              }
              if (k > hc + holes)
                continue;
              if (!arc(v))
                continue;
            }
          }
          if (self(self, i + 1, left - 1, v))
            return true;
        }
        return false;
      };
      G empty{};
      bool possible = dfs(dfs, 0, sparse_count, empty);
      return possible;
    };
    for (Mask a : d0)
      for (Mask b : d1) {
        ++total_pairs;
        if (!sparse_possible(a, b)) {
          ++pruned_pairs;
          continue;
        }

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
            if (!left) {
              if (!free5(chosen, sparse_width) || !last_possible(blocked))
                return false;
              if (emit_witness) {
                std::array<Mask, 5> full{};
                full[sparse] = chosen;
                full[order[0]] = a;
                full[order[1]] = b;
                full[order[2]] = c;
                for (Mask w : d3)
                  if (!(w & blocked)) {
                    full[order[3]] = w;
                    break;
                  }
                std::ofstream f("found.txt");
                f << "FOUND ";
                for (int x = 0; x < 128; x++)
                  if (full[x % 5] >> (x / 5) & 1)
                    f << x + 1 << " ";
                f << "\n";
              }
              return true;
            }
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
  if (!test.exists(3, {18, 16, 18, 5, 16}, 5))
    throw std::runtime_error("known balanced 73-point control failed");
  std::cout << "positive 73 control passed" << std::endl;
  total_pairs = pruned_pairs = test.triples = 0;
  emit_witness = true;
  int cases = 0;
  for (int kind = 0; kind < 2; kind++)
    for (int r = 0; r < 3; r++) {
      std::array<int, 5> sizes = kind ? std::array<int, 5>{17, 17, 17, 5, 17}
                                      : std::array<int, 5>{18, 18, 18, 5, 16};
      sizes[r] = kind ? 18 : 17;
      std::cout << "testing";
      for (int c : sizes)
        std::cout << ' ' << c;
      std::cout << std::endl;
      if (test.exists(3, sizes, 5))
        throw std::runtime_error("74-position witness saved");
      ++cases;
      std::cout << "closed " << cases << " pairs " << total_pairs
                << " excluded by sparse tests " << pruned_pairs
                << " fallback triples " << test.triples << std::endl;
    }
  std::cout << "all six remaining cases excluded" << std::endl;
}
