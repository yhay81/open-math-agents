#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using T = uint64_t;
using U = __uint128_t;
U bit(int i) { return U(1) << i; }
int pop(U x) { return std::popcount((T)x) + std::popcount((T)(x >> 64)); }
int low(U x) {
  return T(x) ? std::countr_zero(T(x)) : 64 + std::countr_zero(T(x >> 64));
}
T rev(T x) {
  x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
  x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
  x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
  return __builtin_bswap64(x);
}

struct Test {
  int budget;
  std::array<std::vector<U>, 9> rows;
  U forced = 0, answer = 0;
  unsigned long long nodes = 0;
  Test(int budget, U mask) : budget(budget) {
    std::array<std::vector<U>, 9> raw;
    for (int d = 1; 7 * d < 256; d++)
      for (int a = 0; a + 7 * d < 256; a++) {
        bool active = true;
        U e = 0;
        for (int j = 0; j < 8; j++) {
          int x = a + j * d;
          if (x % 2)
            e |= bit(x / 2);
          else if (!(mask & bit(x / 2))) {
            active = false;
            break;
          }
        }
        if (active) {
          if (!e)
            std::abort();
          if (pop(e) == 1)
            forced |= e;
          else
            raw[pop(e)].push_back(e);
        }
      }
    std::array<U, 128> adj{};
    for (int sz = 2; sz <= 8; sz++) {
      auto &rs = raw[sz];
      std::sort(rs.begin(), rs.end());
      rs.erase(std::unique(rs.begin(), rs.end()), rs.end());
      for (U e : rs) {
        if (e & forced)
          continue;
        bool redundant = false;
        for (U q = e; q; q &= q - 1)
          if (adj[low(q)] & e) {
            redundant = true;
            break;
          }
        if (redundant)
          continue;
        if (sz == 2) {
          int i = low(e), j = low(e ^ bit(i));
          adj[i] |= bit(j);
          adj[j] |= bit(i);
        }
        rows[sz].push_back(e);
      }
    }
  }
  bool dfs(U holes, U blocked) {
    nodes++;
    int left = budget - pop(holes);
    if (left < 0)
      return false;
    U used = 0, best = 0;
    int minimum = 9, count = 0;
    for (int sz = 2; sz <= 8; sz++)
      for (U e : rows[sz])
        if (!(holes & e)) {
          U choices = e & ~blocked;
          if (!choices)
            return false;
          if (!(used & choices)) {
            used |= choices;
            if (++count > left)
              return false;
          }
          int n = pop(choices);
          if (n < minimum) {
            minimum = n;
            best = choices;
          }
        }
    if (!best) {
      answer = holes;
      return true;
    }
    // The first hole in the chosen uncovered edge selects its branch.
    for (U q = best; q; q &= q - 1) {
      U v = q & -q;
      if (dfs(holes | v, blocked))
        return true;
      blocked |= v;
    }
    return false;
  }
};
int main(int ac, char **av) {
  if (ac != 1)
    return 2;
  int b = 35;
  U small[] = {
      U(T(9179870919888191359ULL)) | (U(T(17257509943329525423ULL)) << 64),
      U(T(18301493287279550399ULL)) | (U(T(18374119097041127550ULL)) << 64)};
  unsigned long long sum = 0;
  for (int i = 0; i < 2; i++)
    for (int pos = 0; pos < 2; pos++) {
      U candidate = small[i];
      if (pos)
        candidate = (U(rev(T(candidate))) << 64) | rev(T(candidate >> 64));
      Test t(b, candidate);
      bool yes = t.dfs(t.forced, 0);
      sum += t.nodes;
      if (yes) {
        std::cout << "possible " << i << " at " << pos << " budget " << b
                  << " integral outside-hole mask " << T(t.answer) << " "
                  << T(t.answer >> 64) << " total nodes " << sum << std::endl;
        return 1;
      }
    }
  std::cout << "all 4 parity patterns excluded with outside-hole budget " << b
            << ", total nodes " << sum << std::endl;
}