#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
using U = Mask;
using W = __uint128_t;

U bit(int i) { return U(1) << i; }
W bit128(int i) { return W(1) << i; }
int pop(W x) { return std::popcount(U(x)) + std::popcount(U(x >> 64)); }

U reverse64(U x) {
  x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
  x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
  x = ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((x & 0x0f0f0f0f0f0f0f0fULL) << 4);
  return __builtin_bswap64(x);
}
W reverse128(W x) {
  return W(reverse64(U(x >> 64))) | (W(reverse64(U(x))) << 64);
}

struct Rule64 {
  U l, r;
};
struct Trigger {
  U needed, off;
};
struct Check {
  int k, target;
  std::array<int, 65> ranks{};
  std::array<uint8_t, 65536> small{};
  std::array<std::vector<Rule64>, 64> rows;
  std::array<std::vector<Trigger>, 64> fires;
  std::array<U, 64> one{};
  U left;
  long long found = 0, nodes = 0, root = 0;
  std::vector<W> output;
  bool reflect;
  bool positive = false;
  std::array<U, 7> leftCols{}, rightCols{}, pending{};
  int nPending = 0;
  Check(int k, int target, const std::array<int, 65> &caps, bool reflect)
      : k(k), target(target), ranks(caps), reflect(reflect) {
    for (int i = 0; i < 64; i++) {
      leftCols[i % 7] |= bit(i);
      rightCols[(64 + i) % 7] |= bit(i);
    }
    std::vector<unsigned> shortEdges;
    for (int d = 1; (k - 1) * d < 16; d++)
      for (int x = 0; x + (k - 1) * d < 16; x++) {
        unsigned e = 0;
        for (int t = 0; t < k; t++)
          e |= 1u << (x + t * d);
        shortEdges.push_back(e);
      }
    for (unsigned s = 0; s < 65536; s++) {
      unsigned line = 0;
      for (auto e : shortEdges)
        if ((e & s) == e) {
          line = e;
          break;
        }
      if (!line)
        small[s] = std::popcount(s);
      else
        for (unsigned q = line; q; q &= q - 1)
          small[s] = std::max(small[s], small[s ^ (q & -q)]);
    }
    for (int i = 0; i < 64; i++)
      for (int d = 1; (k - 1) * d <= 64 + i; d++) {
        Rule64 r{};
        for (int j = 1; j < k; j++) {
          int x = 64 + i - j * d;
          if (x < 64)
            r.l |= bit(x);
          else
            r.r |= bit(x - 64);
        }
        rows[i].push_back(r);
      }
  }
  int cap(U a) {
    return small[a & 65535] + small[(a >> 16) & 65535] +
           small[(a >> 32) & 65535] + small[a >> 48];
  }
  void dfs(U chosen, U rem, int need) {
    nodes++;
    if (positive) {
      for (int j = 0; j < nPending; j++)
        if (!((chosen | (need ? rem : 0)) & pending[j]))
          return;
    }
    if (!need) {
      found++;
      W w = W(left) | (W(chosen) << 64);
      output.push_back(w);
      if (reflect)
        output.push_back(reverse128(w));
      return;
    }
    if (std::popcount(rem) < need || cap(rem) < need)
      return;
    int i = std::countr_zero(rem);
    if (ranks[64 - i] < need)
      return;
    rem ^= bit(i);
    U next = rem & ~one[i];
    for (auto e : fires[i])
      if ((chosen & e.needed) == e.needed)
        next &= ~e.off;
    dfs(chosen | bit(i), next, need - 1);
    dfs(chosen, rem, need);
  }
  void fixed(U a) {
    left = a;
    nPending = 0;
    if (positive)
      for (int r = 0; r < 7; r++)
        if (!(a & leftCols[r]))
          pending[nPending++] = rightCols[r];
    U available = ~U(0);
    for (int i = 0; i < 64; i++) {
      fires[i].clear();
      one[i] = 0;
      for (auto e : rows[i])
        if (!e.r && (e.l & a) == e.l) {
          available ^= bit(i);
          break;
        }
    }
    std::array<std::vector<U>, 9> acts;
    for (int i = 0; i < 64; i++)
      if (available & bit(i))
        for (auto e : rows[i])
          if (e.r && (a & e.l) == e.l && (e.r & ~available) == 0) {
            U q = e.r | bit(i);
            acts[std::popcount(q)].push_back(q);
            int x = 63 - std::countl_zero(e.r);
            U earlier = e.r ^ bit(x);
            if (!earlier)
              one[x] |= bit(i);
            else
              fires[x].push_back({earlier, bit(i)});
          }
    for (int z = 0; z < 2; z++) {
      U used = ~available;
      int holes = std::popcount(used);
      for (int sz = 2; sz <= k; sz++) {
        auto &v = acts[sz];
        if (z)
          std::reverse(v.begin(), v.end());
        for (U e : v)
          if (!(used & e)) {
            used |= e;
            holes++;
          }
      }
      if (64 - holes < target) {
        root++;
        return;
      }
    }
    dfs(0, available, target);
  }
};

class HalfIntervals {
  std::array<int, 65> rank{};
  std::array<std::vector<Mask>, 64> predecessors;
  std::vector<Mask> solutions;

  bool extend(int pos, int count, Mask chosen, int length, int target,
              bool once) {
    if (pos && count + rank[length - pos] < target)
      return false;
    if (pos == length) {
      if (count != target)
        return false;
      solutions.push_back(chosen);
      return once;
    }
    if (count < target) {
      bool allowed = true;
      for (Mask required : predecessors[pos]) {
        if ((chosen & required) == required) {
          allowed = false;
          break;
        }
      }
      if (allowed && extend(pos + 1, count + 1, chosen | (Mask(1) << pos),
                            length, target, once))
        return true;
    }
    return extend(pos + 1, count, chosen, length, target, once);
  }

public:
  HalfIntervals(int k) {
    for (int pos = 0; pos < 64; ++pos) {
      for (int d = 1; (k - 1) * d <= pos; ++d) {
        Mask m = 0;
        for (int j = 1; j < k; ++j)
          m |= Mask(1) << (pos - j * d);
        predecessors[pos].push_back(m);
      }
    }
    for (int n = 1; n <= 64; ++n) {
      solutions.clear();
      rank[n] = rank[n - 1] + extend(0, 0, 0, n, rank[n - 1] + 1, true);
    }
    if (rank[64] != (k == 8 ? 51 : 50))
      std::abort();
  }

  const std::array<int, 65> &ranks() const { return rank; }

  std::vector<Mask> catalogue(int k) {
    solutions.clear();
    extend(0, 0, 0, 64, k, false);
    return solutions;
  }
};

std::vector<W> classify(int k, int weight, HalfIntervals &small,
                        bool positive = false, int minQuarter = 0) {
  int max = small.ranks()[64];
  std::vector<W> answer;
  for (int a = std::max(minQuarter, (weight + 1) / 2); a <= max; ++a) {
    auto left = small.catalogue(a);
    Check search(k, weight - a, small.ranks(), a != weight - a);
    search.positive = positive;
    for (U mask : left)
      search.fixed(mask);
    answer.insert(answer.end(), search.output.begin(), search.output.end());
    std::cout << k << " terms, 128 split " << a << "+" << weight - a << ": "
              << search.output.size() << " oriented masks" << std::endl;
  }
  return answer;
}
bool free128(W m, int k) {
  for (int d = 1; (k - 1) * d < 128; d++) {
    W starts = m;
    for (int j = 1; j < k; j++)
      starts &= m >> (j * d);
    if (starts)
      return false;
  }
  return true;
}
void certify_maximum(const std::vector<W> &family, int k, int target) {
  if (family.empty())
    std::abort();
  for (W mask : family) {
    if (pop(mask) != target || !free128(mask, k))
      std::abort();
    for (W holes = ~mask; holes; holes &= holes - 1)
      if (free128(mask | (holes & -holes), k))
        std::abort();
  }
}

int low(W x) {
  return U(x) ? std::countr_zero(U(x)) : 64 + std::countr_zero(U(x >> 64));
}
struct Edge {
  W left, right;
};
struct Opposite {
  int target, k = 7;
  std::array<std::vector<Edge>, 8> all;
  std::array<std::vector<W>, 8> rows;
  std::array<W, 7> cols{};
  std::vector<W> required;
  W answer = 0;
  unsigned long long nodes = 0, root = 0;
  Opposite(int target) : target(target) {
    for (int i = 0; i < 128; i++)
      cols[(128 + i) % 7] |= bit128(i);
    for (int d = 1; 6 * d < 256; d++)
      for (int a = std::max(0, 128 - 6 * d); a + 6 * d < 256; a++) {
        Edge e{};
        for (int t = 0; t < k; t++) {
          int z = a + t * d;
          if (z < 128)
            e.left |= bit128(z);
          else
            e.right |= bit128(z - 128);
        }
        all[pop(e.right)].push_back(e);
      }
  }
  bool rec(W avail, W on, int level) {
    nodes++;
    int spare = pop(avail) - target;
    if (spare < 0)
      return false;
    for (W c : required) {
      W w = avail & c;
      if (!w)
        return false;
      if (!(w & (w - 1)))
        on |= w;
    }
    W used = 0, best = 0;
    int least = 8, packed = 0;
    for (int s = 2; s <= 7; s++)
      for (W e : rows[s])
        if (!(e & ~avail)) {
          W r = e & ~on;
          if (!r)
            return false;
          if (!(used & r)) {
            used |= r;
            if (++packed > spare)
              return false;
          }
          int n = pop(r);
          if (n < least) {
            best = r;
            least = n;
          }
        }
    if (!best) {
      answer = avail;
      return true;
    }
    for (W q = best; q; q &= q - 1) {
      W v = q & -q;
      if (rec(avail ^ v, on, level + 1))
        return true;
      on |= v;
    }
    return false;
  }
  bool fixed(W left, bool pos) {
    required.clear();
    if (pos)
      required.assign(cols.begin(), cols.end());
    W avail = ~W(0);
    for (auto e : all[1])
      if (!(e.left & ~left))
        avail &= ~e.right;
    std::array<W, 128> pair{};
    W used = 0;
    int packed = 0, spare = pop(avail) - target;
    for (int s = 2; s <= 7; s++) {
      auto &here = rows[s];
      here.clear();
      for (auto e : all[s]) {
        if ((e.left & ~left) || (e.right & ~avail))
          continue;
        if (s > 2) {
          bool redundant = false;
          for (W q = e.right; q; q &= q - 1)
            if (pair[low(q)] & e.right) {
              redundant = true;
              break;
            }
          if (redundant)
            continue;
        } else {
          int a = low(e.right), b = low(e.right ^ bit128(a));
          pair[a] |= bit128(b);
          pair[b] |= bit128(a);
        }
        here.push_back(e.right);
        if (!(used & e.right)) {
          used |= e.right;
          if (++packed > spare) {
            root++;
            return false;
          }
        }
      }
    }
    return rec(avail, 0, 0);
  }
};

struct Model {
  int w, z;
  std::array<std::vector<U>, 7> dom;
  std::array<U, 7> possible{};
  std::vector<std::array<U, 7>> cond;
  int maximum = 0;
  Model(int w, int z) : w(w), z(z) {
    for (int r = 0; r < 7; r++) {
      int a = 0, b = (255 - r) / 7 + 1;
      while (a < b && r + 7 * a < 128 && r == w)
        a++;
      while (b > a && r + 7 * (b - 1) >= 128 && r == z)
        b--;
      int n = b - a, holes = n / 7;
      maximum += n - holes;
      for (U m = bit(holes) - 1; m < bit(n);) {
        U f = bit(n) - 1 - m;
        bool good = true;
        for (int d = 1; 6 * d < n && good; d++) {
          U s = f;
          for (int j = 1; j < 7; j++)
            s &= f >> (j * d);
          good = !s;
        }
        if (good)
          dom[r].push_back(f << a);
        U t = m & -m, v = m + t;
        m = v + ((v ^ m) / t >> 2);
      }
      if (dom[r].empty() || dom[r].size() >= 64)
        std::abort();
      possible[r] = bit(dom[r].size()) - 1;
    }
    if (maximum < 191)
      return;
    for (int d = 1; 6 * d < 256; d++)
      if (d % 7)
        for (int a = 0; a + 6 * d < 256; a++) {
          std::array<U, 7> c{};
          bool sat = false;
          for (int j = 0; j < 7; j++) {
            int x = a + j * d, r = x % 7;
            U v = bit(x / 7);
            for (int i = 0; i < (int)dom[r].size(); i++)
              if (!(dom[r][i] & v))
                c[r] |= bit(i);
            if (c[r] == possible[r]) {
              sat = true;
              break;
            }
          }
          if (!sat)
            cond.push_back(c);
        }
  }
  bool search(std::array<U, 7> opts) {
    const std::array<U, 7> *best = nullptr;
    int least = 8;
    for (auto &e : cond) {
      bool okay = false;
      int n = 0;
      for (int r = 0; r < 7; r++) {
        U v = opts[r] & e[r];
        if (v == opts[r]) {
          okay = true;
          break;
        }
        n += v != 0;
      }
      if (!okay) {
        if (!n)
          return false;
        if (n < least) {
          best = &e;
          least = n;
          if (n == 1)
            break;
        }
      }
    }
    if (!best) {
      std::array<U, 4> m{};
      for (int r = 0; r < 7; r++) {
        U x = dom[r][std::countr_zero(opts[r])];
        for (; x; x &= x - 1) {
          int y = r + 7 * std::countr_zero(x);
          m[y / 64] |= bit(y % 64);
        }
      }
      std::ofstream out("twoempty-found.txt");
      for (U v : m)
        out << v << ' ';
      out << '\n';
      return true;
    }
    for (int r = 0; r < 7; r++) {
      U all = opts[r], v = all & (*best)[r];
      if (!v)
        continue;
      opts[r] = v;
      if (search(opts))
        return true;
      opts[r] = all ^ v;
      if (!opts[r])
        return false;
    }
    return false;
  }
};
void checkEmptyPairs() {
  int n = 0;
  for (int w = 0; w < 7; w++)
    for (int z = 0; z < 7; z++)
      if (w != z) {
        Model model(w, z);
        if (model.maximum > 191)
          std::abort();
        if (model.maximum < 191)
          continue;
        n++;
        bool yes = model.search(model.possible);
        std::cout << "left empty " << w << " right empty " << z << " " << yes
                  << std::endl;
        if (yes)
          std::abort();
      }
  if (n != 22)
    std::abort();
  std::cout << n << " admissible pairs, none reached 191\n";
}

bool hasAllResidues(W mask) {
  for (int r = 0; r < 7; ++r) {
    W column = 0;
    for (int i = r; i < 128; i += 7)
      column |= bit128(i);
    if (!(mask & column))
      return false;
  }
  return true;
}
void exclude(int opposite, const std::vector<W> &halves, int cardinality,
             std::size_t expected, bool mustBePositive) {
  if (halves.size() != expected)
    std::abort();
  Opposite checker(opposite);
  for (W mask : halves) {
    if (pop(mask) != cardinality || !free128(mask, 7))
      std::abort();
    bool positive = hasAllResidues(mask);
    if (mustBePositive && !positive)
      std::abort();
    // The separate empty-pair check rules out two halves with missing residues.
    if (checker.fixed(mask, !positive))
      std::abort();
  }
  std::cout << cardinality << " + " << opposite << ", " << expected
            << " examined, no extension" << std::endl;
}
int main() {
  checkEmptyPairs();
  HalfIntervals small(7);
  std::ofstream ranks("ranks.log");
  for (int i = 1; i <= 64; i++)
    ranks << "rank " << i << " " << small.ranks()[i] << '\n';
  ranks.close();
  if (!ranks)
    return 4;
  auto maximum = classify(7, 98, small);
  certify_maximum(maximum, 7, 98);
  exclude(93, maximum, 98, 5120, false);
  exclude(94, classify(7, 97, small), 97, 920584, false);
  exclude(95, classify(7, 96, small, true), 96, 8632, true);
  exclude(96, classify(7, 95, small, true, 49), 95, 805038, true);
  std::cout << "all cases except the two central-quarter orientations closed"
            << std::endl;
}
