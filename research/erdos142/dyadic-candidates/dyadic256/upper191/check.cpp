#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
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

struct Rule128 {
  W left, right;
};
struct Solver {
  int k, target;
  long long nodes = 0, hits = 0, closedRoot = 0;
  std::array<int, 129> rank{};
  std::array<std::vector<Rule128>, 128> all;
  std::array<std::vector<W>, 128> tail;
  W left = 0;
  Solver(int k, int t, const std::array<int, 65> &caps, int maximum)
      : k(k), target(t) {
    std::copy(caps.begin(), caps.end(), rank.begin());
    for (int n = 65; n <= 128; n++) {
      rank[n] = maximum;
      for (int j = 1; j < n; j++)
        rank[n] = std::min(rank[n], rank[j] + rank[n - j]);
    }
    for (int i = 0; i < 128; i++) {
      int last = 128 + i;
      for (int d = 1; (k - 1) * d <= last; d++) {
        Rule128 e{};
        for (int j = 1; j < k; j++) {
          int x = last - j * d;
          if (x < 128)
            e.left |= bit128(x);
          else
            e.right |= bit128(x - 128);
        }
        all[i].push_back(e);
      }
    }
  }
  bool rec(int i, int n, W cur, W remaining) {
    ++nodes;
    if (n + rank[128 - i] < target || n + pop(remaining) < target)
      return false;
    if (n == target) {
      hits++;
      return true;
    }
    if (i == 128)
      return false;
    if (!(remaining & bit128(i)))
      return rec(i + 1, n, cur, remaining);
    W rem = remaining ^ bit128(i);
    bool take = true;
    for (W e : tail[i])
      if ((e & cur) == e) {
        take = false;
        break;
      }
    if (take && rec(i + 1, n + 1, cur | bit128(i), rem))
      return true;
    return rec(i + 1, n, cur, rem);
  }
  bool fixed(W l) {
    left = l;
    W free = ~W(0);
    std::array<std::vector<W>, 9> residual;
    for (int i = 0; i < 128; i++) {
      tail[i].clear();
      for (auto e : all[i])
        if ((l & e.left) == e.left) {
          if (!e.right) {
            free ^= bit128(i);
            tail[i].clear();
            break;
          }
          tail[i].push_back(e.right);
        }
    }
    int missing = 128 - pop(free);
    for (int i = 0; i < 128; i++)
      if (free & bit128(i))
        for (W e : tail[i])
          if (!(e & ~free))
            residual[pop(e) + 1].push_back(e | bit128(i));
    for (int rev = 0; rev < 2; rev++) {
      W used = ~free;
      int holes = missing;
      for (int j = 2; j <= k; j++) {
        auto &rs = residual[j];
        if (rev)
          std::reverse(rs.begin(), rs.end());
        for (W e : rs)
          if (!(e & used)) {
            used |= e;
            holes++;
          }
      }
      if (128 - holes < target) {
        closedRoot++;
        return false;
      }
    }
    return rec(0, 0, 0, free);
  }
};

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
                        bool positive = false) {
  int max = small.ranks()[64];
  std::vector<W> answer;
  for (int a = (weight + 1) / 2; a <= max; ++a) {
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
void exclude(int k, int opposite, const std::vector<W> &left,
             const HalfIntervals &small, int maximum) {
  Solver search(k, opposite, small.ranks(), maximum);
  for (W m : left)
    if (search.fixed(m))
      std::abort();
  std::cout << k << " terms, 256 split " << pop(left.front()) << "+" << opposite
            << ": " << left.size() << " left masks, zero completions"
            << std::endl;
}
int main() {
  HalfIntervals small(7);
  auto full = classify(7, 98, small), near = classify(7, 97, small);
  if (full.size() != 5120 || near.size() != 920584)
    std::abort();
  certify_maximum(full, 7, 98);
  exclude(7, 94, full, small, 98);
  exclude(7, 95, near, small, 98);
  auto positive = classify(7, 96, small, true);
  if (positive.size() != 8632)
    std::abort();
  for (W m : positive) {
    if (pop(m) != 96 || !free128(m, 7))
      std::abort();
    for (int r = 0; r < 7; r++) {
      bool present = false;
      for (int i = r; i < 128; i += 7)
        present |= bool(m & bit128(i));
      if (!present)
        std::abort();
    }
  }
  exclude(7, 96, positive, small, 98);
  std::cout << "r7(256) <= 191" << std::endl;
}
