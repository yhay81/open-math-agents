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

struct Edge {
  U left, right;
};
struct Solver {
  int target, k = 8;
  std::array<std::vector<Edge>, 9> all;
  std::array<std::vector<U>, 9> rows;
  std::array<U, 7> cols{};
  std::vector<U> required;
  U answer = 0;
  unsigned long long nodes = 0, root = 0;
  Solver(int target) : target(target) {
    for (int i = 0; i < 128; i++)
      cols[(128 + i) % 7] |= bit(i);
    for (int d = 1; 7 * d < 256; d++)
      for (int a = std::max(0, 128 - 7 * d); a + 7 * d < 256; a++) {
        Edge e{};
        for (int t = 0; t < k; t++) {
          int z = a + t * d;
          if (z < 128)
            e.left |= bit(z);
          else
            e.right |= bit(z - 128);
        }
        all[pop(e.right)].push_back(e);
      }
  }
  bool rec(U avail, U on, int level) {
    nodes++;
    int spare = pop(avail) - target;
    if (spare < 0)
      return false;
    for (U c : required) {
      U w = avail & c;
      if (!w)
        return false;
      if (!(w & (w - 1)))
        on |= w;
    }
    U used = 0, best = 0;
    int least = 9, packed = 0;
    for (int s = 2; s <= 8; s++)
      for (U e : rows[s])
        if (!(e & ~avail)) {
          U r = e & ~on;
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
    for (U q = best; q; q &= q - 1) {
      U v = q & -q;
      if (rec(avail ^ v, on, level + 1))
        return true;
      on |= v;
    }
    return false;
  }
  bool fixed(U left, bool pos) {
    required.clear();
    if (pos)
      required.assign(cols.begin(), cols.end());
    U avail = ~U(0);
    for (auto e : all[1])
      if (!(e.left & ~left))
        avail &= ~e.right;
    std::array<U, 128> pair{};
    U used = 0;
    int packed = 0, spare = pop(avail) - target;
    for (int s = 2; s <= 8; s++) {
      auto &here = rows[s];
      here.clear();
      for (auto e : all[s]) {
        if ((e.left & ~left) || (e.right & ~avail))
          continue;
        if (s > 2) {
          bool redundant = false;
          for (U q = e.right; q; q &= q - 1)
            if (pair[low(q)] & e.right) {
              redundant = true;
              break;
            }
          if (redundant)
            continue;
        } else {
          int a = low(e.right), b = low(e.right ^ bit(a));
          pair[a] |= bit(b);
          pair[b] |= bit(a);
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

struct Family {
  std::array<std::vector<U>, 7> rows;
  Solver solve{98};
  unsigned long long count = 0;
  Family() {
    for (int r = 0; r < 7; r++) {
      int n = (127 - r) / 7 + 1;
      for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) {
          bool ok = true;
          U left = 0;
          for (int d = 1; 7 * d < n; d++)
            for (int x = 0; x + 7 * d < n; x++) {
              bool hit = false;
              for (int j = 0; j < 8; j++)
                hit |= (x + j * d == a || x + j * d == b);
              ok &= hit;
            }
          if (!ok)
            continue;
          for (int i = 0; i < n; i++)
            if (i != a && i != b)
              left |= bit(r + 7 * i);
          rows[r].push_back(left);
        }
      if (rows[r].size() != (n == 19 ? 6 : 9))
        std::abort();
    }
  }
  bool walk(int missing, int r, U m) {
    if (r == 7) {
      count++;
      if (pop(m) != 98)
        std::abort();
      if (solve.fixed(m, true)) {
        std::cout << "found " << T(m) << ' ' << T(m >> 64) << ' '
                  << T(solve.answer) << ' ' << T(solve.answer >> 64)
                  << std::endl;
        return true;
      }
      return false;
    }
    if (r == missing)
      return walk(missing, r + 1, m);
    for (U add : rows[r])
      if (walk(missing, r + 1, m | add))
        return true;
    return false;
  }
};
void check_short_rank() {
  std::vector<T> edges;
  for (int step = 1; 7 * step < 36; ++step) {
    for (int first = 0; first + 7 * step < 36; ++first) {
      T e = 0;
      for (int j = 0; j < 8; ++j)
        e |= T(1) << (first + j * step);
      edges.push_back(e);
    }
  }
  for (int a = 0; a < 36; ++a)
    for (int b = 0; b < a; ++b)
      for (int c = 0; c < b; ++c)
        for (int d = 0; d < c; ++d) {
          T holes = (T(1) << a) | (T(1) << b) | (T(1) << c) | (T(1) << d);
          if (std::all_of(edges.begin(), edges.end(),
                          [&](T e) { return (e & holes) != 0; }))
            std::abort();
        }
}

int main() {
  check_short_rank();
  Family f;
  for (int missing = 2; missing < 7; missing++) {
    if (f.walk(missing, 0, 0))
      return 1;
    std::cout << "closed missing " << missing << ", count " << f.count
              << " nodes " << f.solve.nodes << " root " << f.solve.root
              << std::endl;
  }
  if (f.count != 1180980)
    std::abort();
}
