// Enumerate and independently test central reflection cores on 128 sites.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using U = uint32_t;
using W = uint64_t;
int pc(U x) { return std::popcount(x); }
int lo(U x) { return std::countr_zero(x); }
struct Pattern {
  U first, second;
};
std::array<std::vector<Pattern>, 2> cross;
std::array<std::array<std::vector<U>, 32>, 2> foreign;
std::array<int, 65536> ranks;
int cap(U v) { return ranks[v & 65535] + ranks[v >> 16]; }
std::array<U, 32> adj;
std::array<std::vector<U>, 32> events;
long long processed[2]{}, branches = 0, viable = 0;
int goal, need, gate, countF;
U result;
void prepare() {
  for (U v = 1; v < 65536; v++) {
    ranks[v] = pc(v);
    for (int d = 1; 4 * d < 16; d++) {
      U start = v & (v >> d) & (v >> (2 * d)) & (v >> (3 * d)) & (v >> (4 * d));
      if (!start)
        continue;
      U bit = start & -start;
      ranks[v] = 0;
      for (int j = 0; j < 5; j++)
        ranks[v] = std::max(ranks[v], ranks[v ^ (bit << (j * d))]);
      break;
    }
  }
  for (int a = 0; a < 128; a++)
    for (int d = 1; a + 4 * d < 128; d++) {
      U parts[2]{};
      for (int k = 0; k < 5; k++) {
        int site = a + k * d;
        int j = site % 2 ? (127 - site) / 2 : site / 2;
        parts[j % 2] |= U(1) << (j / 2);
      }
      for (int p = 0; p < 2; p++) {
        if (parts[1 - p])
          cross[p].push_back({parts[p], parts[1 - p]});
        else {
          U e = parts[p];
          int top = 31 - std::countl_zero(e);
          foreign[p][top].push_back(e ^ (U(1) << top));
        }
      }
    }
  for (int p = 0; p < 2; p++) {
    auto &rows = cross[p];
    std::sort(rows.begin(), rows.end(), [](auto a, auto b) {
      return std::pair{a.first, a.second} < std::pair{b.first, b.second};
    });
    rows.erase(std::unique(rows.begin(), rows.end(),
                           [](auto a, auto b) {
                             return a.first == b.first && a.second == b.second;
                           }),
               rows.end());
    for (auto &list : foreign[p]) {
      std::sort(list.begin(), list.end());
      list.erase(std::unique(list.begin(), list.end()), list.end());
    }
  }
}

using H = unsigned __int128;
std::string decimal(H x) {
  std::string s;
  for (; x; x /= 10)
    s += '0' + int(x % 10);
  std::reverse(s.begin(), s.end());
  return s;
}
unsigned long long exceptional = 0;
U anchor;
int anchorParity, extra;
unsigned long long cores = 0, extendable = 0;
std::unordered_set<W> corewords;
bool honest(H x) {
  for (int d = 1; 4 * d < 128; d++)
    if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
      return false;
  return true;
}
int bitcount(H x) { return std::popcount(W(x)) + std::popcount(W(x >> 64)); }
void save(H x) {
  if (bitcount(x) != 74 || !honest(x))
    throw 73;
  std::ofstream o("found.txt");
  for (int i = 0; i < 128; i++)
    if (x >> i & 1)
      o << i + 1 << " ";
  o << std::endl;
  std::exit(1);
}
// Reconstruct the ordinary 128-site set before testing unrestricted extensions.
void record(U opposite) {
  W word = 0;
  for (int t = 0; t < 64; t++)
    if (((t % 2 == anchorParity ? anchor : opposite) >> (t / 2)) & 1)
      word |= W(1) << t;
  if (!corewords.insert(word).second)
    return;
  ++cores;
  H x = 0;
  for (int t = 0; t < 64; t++)
    if (word >> t & 1) {
      x |= H(1) << (2 * t);
      x |= H(1) << (127 - 2 * t);
    }
  if (!honest(x))
    throw 57;
  if (2 * goal == 72) {
    unsigned residues = 0;
    for (int j = 0; j < 128; j++)
      if (x >> j & 1)
        residues |= 1u << (j % 5);
    if (residues == 31) {
      ++exceptional;
      static std::ofstream examples("exceptional72.txt");
      examples << decimal(x) << std::endl;
    }
  }
  H eligible = 0;
  for (H t = ~x; t; t &= t - 1) {
    H b = t & -t;
    if (honest(x | b))
      eligible |= b;
  }
  if (eligible)
    ++extendable;
  auto choose = [&](auto &self, H selected, H avail, int need) -> void {
    if (!need) {
      save(selected);
      return;
    }
    while (bitcount(avail) >= need) {
      H b = avail & -avail;
      avail ^= b;
      if (honest(selected | b))
        self(self, selected | b, avail, need - 1);
    }
  };
  choose(choose, x, eligible, 74 - bitcount(x));
}
// A proper coloring of the compatibility graph bounds the size of an
// independent AP-free completion.
bool dfs(U pool, U chosen, int n) {
  if (n == need) {
    record(chosen);
    return false;
  }
  if (pc(pool) + n < need || cap(pool | chosen) < need)
    return false;
  ++branches;
  int vertices[32], bound[32], size = 0, colors = 0;
  U open = pool;
  while (open) {
    ++colors;
    U c = open;
    while (c) {
      U bit = c & -c;
      int v = lo(bit);
      vertices[size] = v;
      bound[size++] = colors;
      open ^= bit;
      c &= ~(bit | adj[v]);
    }
  }
  for (int i = size - 1; i >= 0; i--) {
    if (n + bound[i] < need)
      return false;
    int v = vertices[i];
    U b = U(1) << v, next = chosen | b, rest = pool & adj[v];
    bool ok = true;
    std::array<std::pair<int, int>, 256> edits;
    int nedit = 0;
    for (U e : events[v]) {
      U gap = e & ~next;
      if (!gap) {
        ok = false;
        break;
      }
      if (!(gap & (gap - 1))) {
        rest &= ~gap;
        continue;
      }
      if ((rest & gap) != gap || pc(gap) != 2)
        continue;
      int i = lo(gap), j = lo(gap & (gap - 1));
      U bi = U(1) << i, bj = U(1) << j;
      if (adj[i] & bj) {
        edits[nedit++] = {i, j};
        adj[i] ^= bj;
        adj[j] ^= bi;
      }
    }
    bool found = ok && dfs(rest, next, n + 1);
    while (nedit) {
      auto [i, j] = edits[--nedit];
      adj[i] |= U(1) << j;
      adj[j] |= U(1) << i;
    }
    if (found)
      return true;
    pool ^= b;
  }
  return false;
}
bool complete(int p, U f) {
  need = goal - pc(f);
  U all = ~U(0);
  for (auto e : cross[p])
    if ((e.first & f) == e.first && !(e.second & (e.second - 1)))
      all &= ~e.second;
  if (cap(all) < need)
    return false;
  for (int j = 0; j < 32; j++) {
    adj[j] = all & ~(U(1) << j);
    events[j].clear();
  }
  for (auto e : cross[p])
    if ((e.first & f) == e.first && (e.second & all) == e.second) {
      U a = e.second;
      if (pc(a) == 2) {
        int x = lo(a), y = lo(a & (a - 1));
        adj[x] &= ~(U(1) << y);
        adj[y] &= ~(U(1) << x);
      } else if (pc(a) > 2)
        for (U t = a; t; t &= t - 1)
          events[lo(t)].push_back(a);
    }
  ++viable;
  return dfs(all, 0, 0);
}
void visit(int p, int j, U chosen, int n) {
  if (j == 32) {
    if (n < gate)
      return;
    processed[p]++;
    anchor = chosen;
    anchorParity = p;
    if (complete(p, chosen)) {
      std::vector<int> S;
      for (int z = 0; z < 128; z++) {
        int t = z % 2 ? (127 - z) / 2 : z / 2;
        if (((t % 2 == p ? chosen : result) >> (t / 2)) & 1)
          S.push_back(z + 1);
      }
      if (int(S.size()) != 2 * goal)
        throw 77;
      for (int a = 1; a <= 128; a++)
        for (int d = 1; a + 4 * d <= 128; d++) {
          bool all = true;
          for (int k = 0; k < 5; k++)
            all &= std::binary_search(S.begin(), S.end(), a + k * d);
          if (all)
            throw 78;
        }
      std::ofstream o(goal >= 37 ? "found.txt" : "control.txt");
      for (int x : S)
        o << x << " ";
      o << std::endl;
      std::cout << "YES " << 2 * goal << " masks " << processed[p] << std::endl;
      std::exit(1);
    }
    return;
  }
  U tail = ~U(0) << j;
  if (n + cap(tail) < gate)
    return;
  bool ok = true;
  for (U e : foreign[p][j])
    if ((e & chosen) == e) {
      ok = false;
      break;
    }
  if (ok)
    visit(p, j + 1, chosen | (U(1) << j), n + 1);
  visit(p, j + 1, chosen, n);
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  goal = std::stoi(argv[1]);
  if (goal != 35 && goal != 36 && goal != 37)
    return 2;
  gate = (goal + 1) / 2;
  prepare();
  for (int p = 0; p < 2; p++) {
    visit(p, 0, 0, 0);
    std::cout << "completed " << p << " masks " << processed[p] << " viable "
              << viable << " nodes " << branches << std::endl;
  }
  if ((goal == 35 && (cores != 276380 || extendable != 18984)) ||
      (goal == 36 && (cores != 555 || extendable != 0 || exceptional != 15)) ||
      (goal == 37 && cores != 0))
    return 3;
  std::cout << "exhausted symmetric cores of size " << 2 * goal << " total "
            << cores << " extendable " << extendable << " no completion to 74"
            << std::endl;
}
