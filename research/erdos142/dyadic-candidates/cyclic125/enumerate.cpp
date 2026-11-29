#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using U = uint32_t;
constexpr U all = (1u << 25) - 1;
constexpr int pow5[] = {1, 5, 25, 125, 625};
U bit(int i) { return U(1) << i; }
using V = std::array<int, 5>;
U affine(U m, int u, int t) {
  U r = 0;
  for (; m; m &= m - 1)
    r |= bit((u * std::countr_zero(m) + t) % 25);
  return r;
}
void subsets(std::vector<unsigned char> &f) {
  for (int i = 0; i < 25; i++) {
    U t = bit(i);
    for (U j = 0; j <= all; j += 2 * t)
      for (U k = 0; k < t; k++)
        f[j + t + k] &= f[j + k];
  }
}
struct Sweep {
  std::vector<unsigned char> cyclic, plane, visited;
  std::array<U, 5> fiber{};
  std::array<int, 3125> occ{}, plan{}, sum{}, hm{}, sm{};
  std::array<V, 3125> digs{};
  std::array<std::vector<int>, 5> opts;
  std::vector<V> rows;
  std::array<int, 25> vals{};
  V perm{}, selected{}, cap{};
  long work = 0, pass = 0, got = 0;
  U currentH = 0;
  std::ofstream out{"all-matrices.tsv"};
  Sweep() : cyclic(all + 1, 1), plane(all + 1, 1), visited(all + 1) {
    std::set<V> unit;
    for (int a = 0; a < 25; a++) {
      fiber[a % 5] |= bit(a);
      for (int d = 1; d < 25; d++) {
        U e = 0;
        V v;
        for (int i = 0; i < 5; i++) {
          int x = (a + i * d) % 25;
          e |= bit(x);
          v[x % 5] = x;
        }
        cyclic[e] = 0;
        if (d % 5)
          unit.insert(v);
      }
    }
    rows.assign(unit.begin(), unit.end());
    if (rows.size() != 250 || !out)
      std::abort();
    for (int t = 0; t < 5; t++) {
      U vert = 0;
      for (int j = 0; j < 5; j++)
        vert |= bit(t + 5 * j);
      plane[vert] = 0;
      for (int s = 0; s < 5; s++) {
        U e = 0;
        for (int x = 0; x < 5; x++)
          e |= bit(x + 5 * ((s * x + t) % 5));
        plane[e] = 0;
      }
    }
    subsets(cyclic);
    subsets(plane);
    for (int code = 0; code < 3125; code++)
      for (int i = 0; i < 5; i++) {
        int c = code / pow5[i] % 5;
        digs[code][i] = c;
        sum[code] += c;
        if (c)
          sm[code] |= bit(i);
        if (c == 4)
          hm[code] |= bit(i);
      }
    for (U m = 0; m <= all; m++)
      if (cyclic[m] || plane[m]) {
        int code = 0;
        for (int i = 0; i < 5; i++)
          code += pow5[i] * std::popcount(fiber[i] & m);
        if (cyclic[m])
          occ[code] = 1;
        if (plane[m])
          plan[code] = 1;
      }
    // This checked inequality justifies skipping all heavy supports of
    // cardinality below five.
    for (int c = 0; c < 3125; c++)
      if (occ[c] && sum[c] > 12 + std::popcount((unsigned)hm[c]))
        std::abort();
  }
  void rec(int idx, int need) {
    if (idx == 5) {
      if (need == 0) {
        got++;
        out << currentH;
        for (int c : selected)
          out << ' ' << c;
        out << '\n';
      }
      return;
    }
    int g = perm[idx];
    int rem = 0;
    for (int k = idx + 1; k < 5; k++)
      rem += cap[perm[k]];
    for (int x : opts[g]) {
      int n = sum[x];
      if (n + rem < need)
        break;
      if (n > need)
        continue;
      selected[g] = x;
      std::array<int, 5> earlier;
      for (int i = 0; i < 5; i++) {
        earlier[i] = vals[g + 5 * i];
        vals[g + 5 * i] = digs[x][i];
      }
      bool ok = true;
      for (const auto &e : rows) {
        int c = 0;
        for (int i = 0; i < 5; i++)
          c += pow5[i] * vals[e[i]];
        if (!plan[c]) {
          ok = false;
          break;
        }
      }
      if (ok)
        rec(idx + 1, need - n);
      for (int i = 0; i < 5; i++)
        vals[g + 5 * i] = earlier[i];
    }
  }
  void run() {
    for (U h = 0; h <= all; h++)
      if (cyclic[h] && !visited[h] && std::popcount(h) >= 5) {
        U f = h;
        for (U x = all ^ h; x; x &= x - 1) {
          U b = x & -x;
          if (cyclic[h | b])
            f |= b;
        }
        V H{}, F{};
        for (int i = 0; i < 25; i++) {
          if (h & bit(i))
            H[i % 5] |= bit(i / 5);
          if (f & bit(i))
            F[i % 5] |= bit(i / 5);
        }
        for (int g = 0; g < 5; g++) {
          cap[g] = -100;
          opts[g].clear();
          for (int c = 0; c < 3125; c++)
            if (occ[c] && hm[c] == H[g] && !(sm[c] & ~F[g])) {
              cap[g] = std::max(cap[g], sum[c]);
              opts[g].push_back(c);
            }
        }
        // Mark the full orbit at every visited representative, including
        // rejected caps.
        for (int u = 1; u < 25; u++)
          if (u % 5)
            for (int t = 0; t < 25; t++)
              visited[affine(h, u, t)] = 1;
        int bound = std::accumulate(cap.begin(), cap.end(), 0);
        if (bound < 65)
          continue;
        ++work;
        currentH = h;
        for (int g = 0; g < 5; g++) {
          auto &ls = opts[g];
          ls.erase(std::remove_if(
                       ls.begin(), ls.end(),
                       [&](int c) { return sum[c] + bound - cap[g] < 65; }),
                   ls.end());
          std::sort(ls.begin(), ls.end(), [&](int a, int b) {
            return sum[a] != sum[b] ? sum[a] > sum[b] : a < b;
          });
          perm[g] = g;
        }
        std::stable_sort(perm.begin(), perm.end(), [&](int a, int b) {
          return opts[a].size() < opts[b].size();
        });
        for (int i = 0; i < 25; i++)
          vals[i] = (h & bit(i)) ? 4 : 0;
        long prev = got;
        rec(0, 65);
        if (got > prev)
          pass++;
        if (work % 100 == 0)
          std::cout << "heavy orbits " << work << " survive projection " << pass
                    << " matrices " << got << std::endl;
      }
    if (!out || work != 1460 || pass != 159 || got != 32655)
      std::abort();
    std::cout << "complete heavy orbits " << work << " survive projection "
              << pass << " matrices " << got << std::endl;
  }
};
int main() {
  Sweep s;
  s.run();
}
