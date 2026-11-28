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
  Lookup(int fixed, int a, int b, U left_short, U right_short) {
    for (const auto &e : cross) {
      if (!(left_short & (U(1) << e.slot[3])) ||
          !(right_short & (U(1) << e.slot[4])))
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
  for (int i = 0; i < n; ++i)
    if (x & (U(1) << i))
      y |= U(1) << (n - 1 - i);
  return y;
}
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  int k = std::atoi(argv[1]), limit = std::atoi(argv[2]),
      target = std::atoi(argv[3]), minfree = std::atoi(argv[4]);
  if (k < 13 || k > 18 || target < 73 || target > 74 || minfree < 1 ||
      minfree > 6)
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
  auto few = patterns(25, 18), many = patterns(26, k);
  if (few.size() != 2 || !patterns(26, 19).empty())
    std::abort();
  int cases = 0;
  long long nodes = 0, skipped = 0;
  for (int r = 0; r < 3; ++r)
    for (U u : few)
      for (U v : few) {
        std::array<Lookup, 2> look = {
            Lookup(r, (r + 1) % 3, (r + 2) % 3, u, v),
            Lookup(r, (r + 2) % 3, (r + 1) % 3, u, v)};
        if (k <= 14 && r == 2) {
          skipped += many.size();
          continue;
        }
        U reflected_u = reverse_word(v, 25), reflected_v = reverse_word(u, 25);
        for (U w : many) {
          if (k <= 14 && r == 1 &&
              std::array<U, 3>{u, v, w} >
                  std::array<U, 3>{reflected_u, reflected_v,
                                   reverse_word(w, 26)}) {
            ++skipped;
            continue;
          }
          Board set{};
          set[3] = u;
          set[4] = v;
          set[r] = w;
          for (int i : {1, 2}) {
            Solver solver(set, (r + i) % 3, (r + 3 - i) % 3, target - 36 - k,
                          minfree, k, look[i - 1], w);
            if (solver.visit(range(26), 0, range(26))) {
              write(solver.selected, target);
              std::cout << "FOUND " << target << " case " << cases << " nodes "
                        << nodes << std::endl;
              return target == 74 ? 1 : 0;
            }
            nodes += solver.nodes;
          }
          ++cases;
          if (cases % 1000000 == 0)
            std::cout << "progress " << cases << " nodes " << nodes
                      << std::endl;
          if (limit && cases == limit) {
            std::cout << "pilot " << cases << " nodes " << nodes << std::endl;
            return 0;
          }
        }
      }
  std::cout << "exhausted class " << k << " target " << target << " minfree "
            << minfree << " cases " << cases << " reflected " << skipped
            << " nodes " << nodes << std::endl;
  return 0;
}
