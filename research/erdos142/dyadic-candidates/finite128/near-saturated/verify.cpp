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
  int k = std::atoi(argv[1]);
  if (k < 15 || k > 17)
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
  auto short_max = patterns(25, 18), short_near = patterns(25, k),
       long_max = patterns(26, 18);
  if (short_max.size() != 2 || long_max.size() != 270 ||
      !patterns(26, 19).empty())
    std::abort();
  long long cases = 0, nodes = 0;
  // Reflection lets us prescribe the short class at 3 as the smaller one.
  for (int r = 0; r < 3; ++r) {
    int a = (r + 1) % 3, b = (r + 2) % 3;
    for (U u : short_max)
      for (U y : long_max) {
        Lookup ab(3, a, b, r, y, 4, u), ba(3, b, a, r, y, 4, u);
        for (U w : short_near) {
          Board board{};
          board[r] = y;
          board[4] = u;
          board[3] = w;
          for (int d = 0; d < 2; ++d) {
            int i = d ? b : a, j = d ? a : b;
            Solver sol(board, i, j, 38 - k, 1, 18, d ? ba : ab, w);
            if (sol.visit(range(width(i)), 0, range(width(j)))) {
              write(sol.selected, 74);
              std::cout << "FOUND 74" << std::endl;
              return 1;
            }
            nodes += sol.nodes;
          }
          ++cases;
          if (cases % 1000000 == 0)
            std::cout << "progress " << cases << " nodes " << nodes
                      << std::endl;
        }
      }
  }
  std::cout << "one saturated long class plus short occupancies " << k
            << ",18: " << cases << " representatives + " << cases
            << " reflected, " << nodes << " search nodes" << std::endl;
  return 0;
}
