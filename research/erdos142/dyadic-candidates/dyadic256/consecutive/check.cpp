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
  Check(int k, int target, const std::array<int, 65> &caps, bool reflect)
      : k(k), target(target), ranks(caps), reflect(reflect) {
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

std::vector<W> classify(int k, int weight, HalfIntervals &small) {
  int max = small.ranks()[64];
  std::vector<W> answer;
  for (int a = (weight + 1) / 2; a <= max; ++a) {
    auto left = small.catalogue(a);
    Check search(k, weight - a, small.ranks(), a != weight - a);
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
struct State {
  W mask;
  U suffix;
};
struct Row {
  W orig;
  U tail;
};
int main() {
  HalfIntervals rank(7);
  auto M = classify(7, 98, rank), L = classify(7, 97, rank);
  certify_maximum(M, 7, 98);
  if (M.size() != 5120 || L.size() != 920584)
    std::abort();
  std::vector<State> top, near;
  for (W w : M)
    top.push_back({w, 0});
  for (W w : L)
    near.push_back({w, 0});
  for (int t = 0; t < 12; t++) {
    int z = 128 + t;
    std::vector<Row> rows;
    for (int d = 1; 6 * d <= z; d++) {
      Row r{};
      for (int j = 1; j < 7; j++) {
        int v = z - j * d;
        if (v < 128)
          r.orig |= W(1) << v;
        else
          r.tail |= U(1) << (v - 128);
      }
      rows.push_back(r);
    }
    auto extend = [&](State m) {
      for (auto r : rows)
        if ((m.mask & r.orig) == r.orig && (m.suffix & r.tail) == r.tail)
          return false;
      return true;
    };
    std::vector<State> high, low = top;
    for (auto m : top)
      if (extend(m)) {
        m.suffix |= U(1) << t;
        high.push_back(m);
      }
    for (auto m : near)
      if (extend(m)) {
        m.suffix |= U(1) << t;
        low.push_back(m);
      }
    top.swap(high);
    near.swap(low);
    if (t == 10) {
      if (near.size() != 1)
        std::abort();
      auto m = near.front();
      for (int i = 0; i < 139; i++) {
        bool have =
            i < 128 ? ((m.mask >> i) & 1) : ((m.suffix >> (i - 128)) & 1);
        if (have != (i % 7 < 6 && i / 7 % 7 < 6))
          std::abort();
      }
    }
    int expected_max[] = {2048, 768, 256, 64, 448, 192, 80, 32, 12, 4, 1, 0};
    if (top.size() != (t < 4 ? expected_max[t] : 0) ||
        (t >= 4 && near.size() != size_t(expected_max[t])))
      std::abort();
    std::cout << "n=" << z + 1 << " sizes " << 98 + t + 1 << " / " << 97 + t + 1
              << ", counts " << top.size() << " / " << near.size() << std::endl;
    if (top.empty() && near.empty())
      break;
  }
}
