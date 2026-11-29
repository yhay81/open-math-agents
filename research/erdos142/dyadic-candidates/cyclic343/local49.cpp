#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using U = uint64_t;
using V = std::array<int, 7>;
constexpr U full = (U(1) << 49) - 1;
U bit(int i) { return U(1) << i; }
struct Square {
  std::vector<U> edges;
  std::array<std::vector<U>, 49> adj;
  std::array<U, 7> cols{};

  std::set<V> forbidden;
  V target{}, order{};
  long long nodes = 0;
  long cases = 0;
  const int total;
  U witness = 0;
  Square(int n) : total(n) {
    std::ifstream in("forbidden.txt");
    std::string z;
    while (in >> z) {
      if (z.size() != 7)
        std::abort();
      V v;
      for (int i = 0; i < 7; i++)
        v[i] = z[i] - '0';
      forbidden.insert(v);
    }
    if (forbidden.size() != 35)
      std::abort();
    std::set<U> rows;
    for (int a = 0; a < 49; a++) {
      cols[a % 7] |= bit(a);
      for (int d = 1; d < 49; d++) {
        U e = 0;
        for (int i = 0; i < 7; i++)
          e |= bit((a + i * d) % 49);
        rows.insert(e);
      }
    }
    edges = {rows.begin(), rows.end()};
    for (U e : edges)
      for (U m = e; m; m &= m - 1)
        adj[std::countr_zero(m)].push_back(e);
  }
  bool assign(U &yes, U &no, U add, U drop) {
    while (add || drop) {
      if ((add & drop) || (yes & drop) || (no & add))
        return false;
      add &= ~yes;
      drop &= ~no;
      U changed = add | drop, selected = add;
      yes |= add;
      no |= drop;
      add = drop = 0;
      for (U m = changed; m; m &= m - 1) {
        int g = std::countr_zero(m) % 7;
        U c = cols[g];
        int minn = std::popcount(yes & c), maxn = 7 - std::popcount(no & c);
        if (minn > target[g] || maxn < target[g])
          return false;
        if (minn == target[g])
          drop |= c & ~yes;
        if (maxn == target[g])
          add |= c & ~no;
      }
      for (U m = selected; m; m &= m - 1)
        for (U e : adj[std::countr_zero(m)])
          if (!(e & no)) {
            U left = e & ~yes;
            if (!left)
              return false;
            if (!(left & (left - 1)))
              drop |= left;
          }
    }
    return true;
  }
  bool back(U yes, U no) {
    ++nodes;
    if ((yes | no) == full) {
      witness = yes;
      return true;
    }
    int selected = -1, small = 100;
    constexpr int choose[8][8] = {{1},
                                  {1, 1},
                                  {1, 2, 1},
                                  {1, 3, 3, 1},
                                  {1, 4, 6, 4, 1},
                                  {1, 5, 10, 10, 5, 1},
                                  {1, 6, 15, 20, 15, 6, 1},
                                  {1, 7, 21, 35, 35, 21, 7, 1}};
    for (int g : order) {
      U left = cols[g] & ~(yes | no);
      if (!left)
        continue;
      int k = target[g] - std::popcount(yes & cols[g]);
      int ways = choose[std::popcount(left)][k];
      if (ways < small) {
        small = ways;
        selected = g;
      }
    }
    U left = cols[selected] & ~(yes | no);
    int k = target[selected] - std::popcount(yes & cols[selected]);
    for (U take = left;; take = (take - 1) & left) {
      if (std::popcount(take) == k) {
        U y = yes, n = no;
        if (assign(y, n, take, left ^ take) && back(y, n))
          return true;
      }
      if (!take)
        break;
    }
    return false;
  }
  void explore(int i, int need) {
    if (i < 7) {
      for (int j = 1; j <= 6; j++)
        if (j + (6 - i) <= need && need <= j + 6 * (6 - i)) {
          target[i] = j;
          explore(i + 1, need - j);
        }
      return;
    }
    if (need)
      return;
    V shape = target;
    std::sort(shape.begin(), shape.end());
    if (total == 32 &&
        (shape == V{1, 1, 6, 6, 6, 6, 6} || shape == V{1, 2, 5, 6, 6, 6, 6}))
      return;
    if (total < 32 && !forbidden.count(shape))
      return;
    for (int a = 0; a < 7; a++)
      for (int d = 1; d < 7; d++) {
        V v;
        for (int i = 0; i < 7; i++)
          v[i] = target[(a + d * i) % 7];
        if (v < target)
          return;
      }
    for (int i = 0; i < 7; i++)
      order[i] = i;
    std::stable_sort(order.begin(), order.end(),
                     [&](int a, int b) { return target[a] > target[b]; });
    U yes = 0, no = 0;
    bool found =
        assign(yes, no, 0, bit(order[0]) | bit(order[1])) && back(yes, no);
    cases++;
    if (found) {
      std::cout << "unexpected mask " << witness << std::endl;
      std::exit(1);
    }
  }
};
int main(int ac, char **av) {
  if (ac != 2)
    return 2;
  Square s(std::stoi(av[1]));
  s.explore(0, s.total);
  std::cout << "size " << s.total << " all target profiles " << s.cases
            << " exhausted, nodes " << s.nodes << std::endl;
}
