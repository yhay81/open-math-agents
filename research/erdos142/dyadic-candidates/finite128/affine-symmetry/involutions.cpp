// Orbit compression for all cyclic reflections and the half turn of 128 sites.
// Axis -1 denotes the translation by 64. An even reflection has two fixed
// sites.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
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
std::array<std::array<std::array<int, 65536>, 2>, 2> ranks;
std::array<int, 2> width{};
int variable[128]{}, group[128]{}, axis, fix, primary, card;
bool twisted = false;
U full(int p) { return width[p] == 32 ? ~U(0) : (U(1) << width[p]) - 1; }
int cap(U v, int p) { return ranks[p][0][v & 65535] + ranks[p][1][v >> 16]; }
std::array<U, 32> adj;
std::array<std::vector<U>, 32> events;
long long processed[2]{}, branches = 0, viable = 0;
int goal, need, gate, countF;
U result;
void prepare() {

  std::fill(variable, variable + 128, -1);
  if (axis == -1 || axis % 2 == 1) {
    width = {32, 32};
    for (int x = 0; x < 128; x++) {
      int j = axis == -1 ? x % 64 : ((x % 2 ? (axis + 128 - x) % 128 : x) / 2);
      group[x] = j % 2;
      variable[x] = j / 2;
    }
  } else {
    for (int x = 0; x < 128; x++) {
      int y = (axis + 128 + (twisted ? 64 * (x & 1) : 0) - x) % 128;
      if (x >= y)
        continue;
      int p = x & 1;
      int j = width[p]++;
      group[x] = group[y] = p;
      variable[x] = variable[y] = j;
    }
    if (!((width[0] == 31 && width[1] == 32) ||
          (width[0] == 32 && width[1] == 31)))
      throw 14;
  }
  // Enforce fixed sites before projecting a forbidden progression onto the two
  // groups.
  std::array<std::vector<U>, 2> pure;
  for (int a = 0; a < 128; a++)
    for (int d = 1; a + 4 * d < 128; d++) {
      U parts[2]{};
      bool inactive = false;
      for (int k = 0; k < 5; k++) {
        int x = a + k * d;
        if (variable[x] < 0) {
          if (!fix)
            inactive = true;
        } else
          parts[group[x]] |= U(1) << variable[x];
      }
      if (inactive)
        continue;
      for (int p = 0; p < 2; p++)
        if (parts[1 - p])
          cross[p].push_back({parts[p], parts[1 - p]});
        else {
          U e = parts[p];
          if (!e)
            throw 15;
          int top = 31 - std::countl_zero(e);
          foreign[p][top].push_back(e ^ (U(1) << top));
          pure[p].push_back(e);
        }
    }
  // An available 16-site mask has exact rank obtained by choosing a hole from
  // any contained edge.
  for (int p = 0; p < 2; p++)
    for (int k = 0; k < 2; k++) {
      std::vector<U> rows;
      for (U e : pure[p])
        if (((e >> (16 * k)) & 65535) == (e >> (16 * k)) &&
            (k == 0 || !(e & 65535)))
          rows.push_back((e >> (16 * k)) & 65535);
      std::sort(rows.begin(), rows.end());
      rows.erase(std::unique(rows.begin(), rows.end()), rows.end());
      auto &t = ranks[p][k];
      for (U v = 1; v < 65536; v++) {
        t[v] = pc(v);
        for (U e : rows)
          if ((e & v) == e) {
            if (!e)
              throw 17;
            t[v] = 0;
            for (U w = e; w; w &= w - 1)
              t[v] = std::max(t[v], t[v ^ (w & -w)]);
            break;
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
bool dfs(U pool, U chosen, int n) {
  if (n == need) {
    result = chosen;
    return true;
  }
  if (pc(pool) + n < need || cap(pool | chosen, 1 - primary) < need)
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
  U all = full(1 - p);
  for (auto e : cross[p])
    if ((e.first & f) == e.first && !(e.second & (e.second - 1)))
      all &= ~e.second;
  if (cap(all, 1 - p) < need)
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
  if (j == width[p]) {
    if (n < gate)
      return;
    processed[p]++;
    if (complete(p, chosen)) {
      std::vector<int> S;
      for (int z = 0; z < 128; z++) {
        int t = variable[z];
        if (t < 0 ? fix : ((group[z] == p ? chosen : result) >> t) & 1)
          S.push_back(z + 1);
      }
      if (int(S.size()) != card)
        throw 77;
      for (int a = 1; a <= 128; a++)
        for (int d = 1; a + 4 * d <= 128; d++) {
          bool all = true;
          for (int k = 0; k < 5; k++)
            all &= std::binary_search(S.begin(), S.end(), a + k * d);
          if (all)
            throw 78;
        }
      std::ofstream o(card >= 74 ? "found.txt" : "replay-control.txt");
      for (int x : S)
        o << x << " ";
      o << std::endl;
      std::cout << "YES " << card << " axis " << (axis + (twisted ? 128 : 0))
                << " fixed " << fix << " masks " << processed[p] << std::endl;
      std::exit(0);
    }
    return;
  }
  U tail = full(p) << j;
  if (n + cap(tail, p) < gate)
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
  if (argc != 4)
    return 2;
  card = std::stoi(argv[1]);
  axis = std::stoi(argv[2]);
  twisted = axis >= 128;
  if (twisted)
    axis -= 128;
  fix = std::stoi(argv[3]);
  if ((twisted && (axis < 0 || axis % 2)) || axis < -1 || axis > 127 ||
      fix < 0 || fix > 1 || card % 2 || ((axis == -1 || axis % 2) && fix))
    return 2;
  goal = card / 2 - fix;
  gate = (goal + 1) / 2;
  prepare();
  for (int p = 0; p < 2; p++) {
    primary = p;
    visit(p, 0, 0, 0);
    std::cout << "completed " << p << " masks " << processed[p] << " viable "
              << viable << " nodes " << branches << std::endl;
  }
  std::cout << "NO " << card << " axis " << (axis + (twisted ? 128 : 0))
            << " fixed " << fix << std::endl;
}
