#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using U = uint32_t;
using H = unsigned __int128;
int pc(U x) { return std::popcount(x); }
int lo(U x) { return std::countr_zero(x); }
int width(int r) { return r < 3 ? 26 : 25; }
U range(int n) { return (U(1) << n) - 1; }
bool safe(U x, int n) {
  for (int d = 1; 4 * d < n; ++d)
    if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
      return false;
  return true;
}
std::vector<U> patterns(int n, int k) {
  std::vector<U> out;
  for (U holes = range(n - k); holes <= range(n);) {
    U m = range(n) ^ holes;
    if (safe(m, n))
      out.push_back(m);
    U b = holes & -holes, up = holes + b;
    holes = up | (((holes ^ up) >> 2) / b);
  }
  return out;
}
std::array<unsigned char, 1 << 13> rank13{};
void init() {
  for (U x = 1; x < rank13.size(); ++x) {
    int val = pc(x);
    for (int d = 1; 4 * d < 13; ++d) {
      U e = x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d));
      if (!e)
        continue;
      U b = e & -e;
      val = 0;
      for (int j = 0; j < 5; ++j)
        val = std::max(val, int(rank13[x ^ (b << (j * d))]));
      break;
    }
    rank13[x] = val;
  }
}
int upper(U x) { return std::min(18, int(rank13[x & 8191] + rank13[x >> 13])); }
U choose(U x, int required) {
  if (upper(x) < required)
    return 0;
  for (int d = 1; 4 * d < 26; ++d) {
    U e = x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d));
    if (!e)
      continue;
    U b = e & -e;
    for (int j = 0; j < 5; ++j) {
      U hit = choose(x ^ (b << (j * d)), required);
      if (hit)
        return hit;
    }
    return 0;
  }
  while (pc(x) > required)
    x &= x - 1;
  return x;
}
struct Cross {
  std::array<int, 5> slot;
};
std::vector<Cross> cross;
using Board = std::array<U, 5>;
struct Lookup {
  using Adj = std::array<U, 26>;
  std::array<std::array<Adj, 256>, 4> table{};
  Lookup(int fixed, int a, int b, int r0, U x0, int r1, U x1) {
    for (const auto &e : cross) {
      if (!(x0 & (U(1) << e.slot[r0])) || !(x1 & (U(1) << e.slot[r1])))
        continue;
      int j = e.slot[fixed];
      table[j / 8][1u << (j % 8)][e.slot[b]] |= U(1) << e.slot[a];
    }
    for (auto &block : table)
      for (unsigned v = 1; v < 256; v++)
        if (!std::has_single_bit(v)) {
          unsigned one = v & -v;
          for (int j = 0; j < 26; ++j)
            block[v][j] = block[v - one][j] | block[one][j];
        }
  }
  Adj get(U fixed) const {
    auto a = table[0][fixed & 255];
    fixed >>= 8;
    for (int c = 1; c < 4; ++c) {
      const auto &z = table[c][fixed & 255];
      fixed >>= 8;
      for (int j = 0; j < 26; ++j)
        a[j] |= z[j];
    }
    return a;
  }
};
struct Solver {
  Board selected;
  int a, b, need, minimum;
  std::array<U, 26> neighbors{};
  long long nodes = 0;
  int max_free;
  Solver(const Board &board, int first, int second, int target, int minfree,
         int maxfree, const Lookup &lookup, U fixed)
      : selected(board), a(first), b(second), need(target),
        minimum(std::max(minfree, target - maxfree)), nodes(0),
        max_free(maxfree) {
    neighbors = lookup.get(fixed);
  }
  bool visit(U admitted, U chosen, U future) {
    ++nodes;
    int size = pc(chosen), cap = std::min(upper(admitted), max_free),
        half = std::min(need / 2, max_free);
    if (cap < need - half)
      return false;
    if (size >= minimum && cap >= need - size) {
      U witness = choose(admitted, need - size);
      if (witness) {
        selected[a] = witness;
        selected[b] = chosen;
        return true;
      }
    }
    if (size == half)
      return false;
    U use = 0;
    for (U todo = future; todo; todo &= todo - 1) {
      U z = todo & -todo;
      if (upper(admitted & ~neighbors[lo(z)]) >= need - half &&
          safe(chosen | z, 26))
        use |= z;
    }
    while (use) {
      if (size + std::min(pc(use), half - size) < std::max(minimum, need - cap))
        return false;
      U z = use & -use;
      use ^= z;
      if (visit(admitted & ~neighbors[lo(z)], chosen | z, use))
        return true;
    }
    return false;
  }
};
void write(const Board &sets, int target) {
  H x = 0;
  for (int i = 0; i < 128; ++i)
    if (sets[i % 5] & (U(1) << (i / 5)))
      x |= H(1) << i;
  int count = std::popcount(uint64_t(x)) + std::popcount(uint64_t(x >> 64));
  if (count != target)
    std::abort();
  for (int d = 1; 4 * d < 128; ++d)
    if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
      std::abort();
  std::ofstream out(target == 74 ? "found.txt" : "positive.txt");
  for (int i = 0; i < 128; ++i)
    if ((x >> i) & 1)
      out << i + 1 << ' ';
  out << std::endl;
}
U reverse_word(U x, int n) {
  U y = 0;
  for (int j = 0; j < n; ++j)
    if (x & (U(1) << j))
      y |= U(1) << (n - 1 - j);
  return y;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  int stage = std::atoi(argv[1]);
  if (stage < 1 || stage > 3)
    return 3;
  init();
  for (int d = 1; 4 * d < 128; ++d)
    if (d % 5)
      for (int t = 0; t + 4 * d < 128; ++t) {
        Cross e;
        for (int i = 0; i < 5; ++i) {
          int n = t + i * d;
          e.slot[n % 5] = n / 5;
        }
        cross.push_back(e);
      }
  std::array<std::vector<U>, 2> pool{patterns(25, 18), patterns(26, 18)};
  if (pool[0].size() != 2 || pool[1].size() != 270 || !patterns(26, 19).empty())
    std::abort();
  long long cases = 0, omitted = 0, nodes = 0;
  for (int r0 = 0; r0 < 5; ++r0)
    for (int r1 = r0 + 1; r1 < 5; ++r1)
      for (int r2 = r1 + 1; r2 < 5; ++r2) {
        std::array<int, 3> fixed{r0, r1, r2};
        if (int(r0 < 3) + int(r1 < 3) + int(r2 < 3) != stage)
          continue;
        std::array<int, 2> free{};
        int k = 0;
        for (int j = 0; j < 5; ++j)
          if (j != r0 && j != r1 && j != r2)
            free[k++] = j;
        int var = r0, first = r1, second = r2, a = free[0], b = free[1];
        for (U x1 : pool[width(first) - 25])
          for (U x2 : pool[width(second) - 25]) {
            Lookup ab(var, a, b, first, x1, second, x2),
                ba(var, b, a, first, x1, second, x2);
            for (U w : pool[width(var) - 25]) {
              // Reflection swaps the outer long classes when the saturated
              // triple is 0,1,2.
              if (stage == 3 && std::array<U, 3>{w, x1, x2} >
                                    std::array<U, 3>{reverse_word(x2, 26),
                                                     reverse_word(x1, 26),
                                                     reverse_word(w, 26)}) {
                ++omitted;
                continue;
              }
              Board board{};
              board[var] = w;
              board[first] = x1;
              board[second] = x2;
              for (int dir = 0; dir < 2; ++dir) {
                int r = dir ? b : a, s = dir ? a : b;
                Solver solver(board, r, s, 20, 1, 18, dir ? ba : ab, w);
                if (solver.visit(range(width(r)), 0, range(width(s)))) {
                  write(solver.selected, 74);
                  std::cout << "FOUND 74" << std::endl;
                  return 1;
                }
                nodes += solver.nodes;
              }
              ++cases;
              if (cases % 1000000 == 0)
                std::cout << "progress " << cases << " nodes " << nodes
                          << std::endl;
            }
          }
      }
  std::cout << "saturated triples with " << stage << " long classes: " << cases
            << " representative masks, " << omitted << " reflected omissions, "
            << nodes << " nodes" << std::endl;
  return 0;
}
