// Independent checker for the five-point residue cases in a 69-set on [1,117].
// A dense-class completion is tested directly against the forbidden positions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
constexpr U one(int i) { return U(1) << i; }
U full(int n) { return one(n) - 1; }
int const sizes[] = {23, 24, 24, 23, 23};
int const maxima[] = {16, 17, 17, 16, 16};
int first(int r) { return r == 0 ? 5 : r; }

// Generate five-progression-free dense masks by depth-first selection of holes.
vector<U> dense(int r, int count) {
  vector<U> answers;
  int n = sizes[r];
  U mandatory = (r == 1 || r == 2) ? one(0) | one(23) : 0;
  auto visit = [&](auto self, int pos, int needed, U misses) -> void {
    if (!needed) {
      U kept = full(n) ^ misses;
      for (int d = 1; 4 * d < n; d++)
        if (kept & (kept >> d) & (kept >> (2 * d)) & (kept >> (3 * d)) &
            (kept >> (4 * d)))
          return;
      answers.push_back(kept);
      return;
    }
    for (int j = pos; j + needed <= n; j++)
      if (!(mandatory & one(j)))
        self(self, j + 1, needed - 1, misses | one(j));
  };
  visit(visit, 0, n - count, 0);
  return answers;
}

bool verify(int s, array<int, 5> deficit) {
  vector<int> role;
  vector<U> patterns[5];
  for (int r = 0; r < 5; r++)
    if (r != s) {
      patterns[r] = dense(r, maxima[r] - deficit[r]);
      role.push_back(r);
    }
  stable_sort(role.begin(), role.end(), [&](int a, int b) {
    return patterns[a].size() < patterns[b].size();
  });
  role.push_back(s);
  auto &ds = patterns[role[3]];
  const int holes = sizes[role[3]] - maxima[role[3]] + deficit[role[3]];
  struct E {
    int p, a, b, c, d;
  };
  vector<E> edges;
  for (int p = 0; p < sizes[s]; p++) {
    int pt = first(s) + 5 * p;
    for (int j = 0; j < 5; j++)
      for (int gap = 1; gap <= 29; gap++)
        if (gap % 5) {
          int start = pt - j * gap;
          if (start < 1 || start + 4 * gap > 117)
            continue;
          int col[5];
          for (int z = start; z <= start + 4 * gap; z += gap)
            col[z % 5] = (z - first(z % 5)) / 5;
          edges.push_back(
              {p, col[role[0]], col[role[1]], col[role[2]], col[role[3]]});
        }
  }
  uint64_t triples = 0, scans = 0;
  for (U a : patterns[role[0]])
    for (U b : patterns[role[1]]) {
      U tab[24][3][256] = {};
      for (auto e : edges)
        if ((a & one(e.a)) && (b & one(e.b)))
          tab[e.p][e.c / 8][one(e.c % 8)] |= one(e.d);
      for (int p = 0; p < sizes[s]; p++)
        for (auto &chunk : tab[p])
          for (unsigned v = 1; v < 256; v++)
            chunk[v] = chunk[v & (v - 1)] | chunk[v & -v];
      for (U c : patterns[role[2]]) {
        ++triples;
        const U lo = c & 255, mid = (c >> 8) & 255, hi = c >> 16;
        auto blocked = [&](int p) {
          return tab[p][0][lo] | tab[p][1][mid] | tab[p][2][hi];
        };
        U must = 0, excluded[24];
        int index[24], avail = 0;
        if (s == 1 || s == 2)
          must = one(0) | one(23);
        U base = must ? (blocked(0) | blocked(23)) : 0;
        if (popcount(base) > holes)
          continue;
        for (int p = 0; p < sizes[s]; p++)
          if (!(must & one(p))) {
            U v = base | blocked(p);
            if (popcount(v) <= holes) {
              excluded[avail] = v;
              index[avail++] = p;
            }
          }
        auto search = [&](auto self, int from, int need, U mask,
                          U used) -> bool {
          if (!need) {
            if (sizes[s] == 23)
              for (int gap = 1; gap <= 5; gap++)
                if (used & (used >> gap) & (used >> (2 * gap)) &
                    (used >> (3 * gap)) & (used >> (4 * gap)))
                  return false;
            ++scans;
            return any_of(ds.begin(), ds.end(),
                          [&](U d) { return !(d & mask); });
          }
          for (int i = from; i + need <= avail; i++) {
            U next = mask | excluded[i];
            if (popcount(next) <= holes &&
                self(self, i + 1, need - 1, next, used | one(index[i])))
              return true;
          }
          return false;
        };
        if (search(search, 0, 5 - popcount(must), base, must))
          return false;
      }
    }
  cout << "CHECKED " << s;
  for (int i : deficit)
    cout << ' ' << i;
  cout << " triples " << triples << " scans " << scans << endl;
  return true;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  int s = atoi(argv[1]);
  if (s != 0 && s != 1 && s != 4)
    return 2;
  int need = 5 - 69;
  for (int i = 0; i < 5; i++)
    if (i != s)
      need += maxima[i];
  array<int, 5> v = {};
  auto run = [&](auto self, int j, int left) -> bool {
    if (j == 5)
      return left > 0 || verify(s, v);
    for (int i = 0; i <= (j == s ? 0 : left); i++) {
      v[j] = i;
      if (!self(self, j + 1, left - i))
        return false;
    }
    return true;
  };
  return run(run, 0, need) ? 0 : 1;
}
