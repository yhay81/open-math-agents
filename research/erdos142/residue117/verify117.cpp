// Check sparse residue classes in a hypothetical 69-point five-progression-free
// subset of [1,117]. The only externally tabulated bound is r_5(115) <= 67,
// https://oeis.org/A003004/b003004.txt . It forces 1,2,116,117 to be used.
// All shorter class bounds used by the verifier are checked here.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>
using Mask = std::uint32_t;
using namespace std;

constexpr int limit = 117;
constexpr Mask bit(int j) { return Mask(1) << j; }
struct Residue {
  int id, length, cap;
  vector<int> points;
  vector<Mask> progressions;
  Mask required = 0;
};
array<Residue, 5> classes;

// Enumerate exactly the admissible patterns with the stated number of holes.
vector<Mask> patterns(const Residue &c, int holes, bool endpoints = true) {
  vector<Mask> out;
  Mask end = bit(c.length);
  for (Mask miss = bit(holes) - 1; miss < end;) {
    if ((!endpoints || !(miss & c.required)) &&
        all_of(c.progressions.begin(), c.progressions.end(),
               [&](Mask a) { return bool(a & miss); }))
      out.push_back((end - 1) ^ miss);
    Mask low = miss & -miss, advanced = miss + low;
    miss = advanced | ((miss ^ advanced) / low >> 2);
  }
  return out;
}

struct Choice {
  int id;
  vector<Mask> possible;
};
struct Edge {
  int sparse, x, y, z, w;
};

// Does some legal pattern in the final dense class avoid the forced holes?
// Each entry is created by enumerating all subsets of the holes of a valid
// pattern.
vector<uint8_t> compatible_holes(const Residue &c, const vector<Mask> &dense) {
  vector<uint8_t> table(bit(c.length));
  for (Mask a : dense) {
    Mask holes = (bit(c.length) - 1) ^ a;
    for (Mask sub = holes;; sub = (sub - 1) & holes) {
      table[sub] = true;
      if (!sub)
        break;
    }
  }
  return table;
}

// The sparse class has at most five points, so it suffices to test at most one
// nonconstant five-term progression when a complete sparse mask is reached.
bool sparse_is_free(Mask set) {
  if (popcount(set) < 5)
    return true;
  int low = countr_zero(set), span = 31 - countl_zero(set) - low;
  if (span % 4)
    return true;
  for (int i = 1; i < 4; i++)
    if (!(set & bit(low + i * (span / 4))))
      return true;
  return false;
}

struct SparseSearch {
  const vector<uint8_t> &compatible;
  int size = 0;
  array<int, 24> position{};
  array<Mask, 24> excluded{};
  Mask result = 0;
  bool choose(int at, int need, Mask selected, Mask holes) {
    if (!need) {
      if (sparse_is_free(selected)) {
        result = selected;
        return true;
      }
      return false;
    }
    for (int j = at; j + need <= size; j++) {
      Mask next = holes | excluded[j];
      if (compatible[next] &&
          choose(j + 1, need - 1, selected | bit(position[j]), next))
        return true;
    }
    return false;
  }
};

bool check_case(int s, int sparse_size, const array<int, 5> &deficit) {
  vector<Choice> c;
  for (const auto &r : classes)
    if (r.id != s)
      c.push_back({r.id, patterns(r, r.length - r.cap + deficit[r.id])});
  sort(c.begin(), c.end(), [](const auto &u, const auto &v) {
    return u.possible.size() < v.possible.size();
  });
  const auto &last = classes[c[3].id];
  int last_holes = last.length - last.cap + deficit[last.id];
  const auto compatible = compatible_holes(last, c[3].possible);
  array<int, 118> coord = {}, role = {};
  for (int j = 0; j < 5; j++) {
    const auto &cls = classes[j == 4 ? s : c[j].id];
    int i = 0;
    for (int x : cls.points) {
      role[x] = j;
      coord[x] = i++;
    }
  }
  vector<Edge> edges;
  for (int d = 1; 4 * d < limit; d++)
    if (d % 5)
      for (int a = 1; a + 4 * d <= limit; a++) {
        int t[5];
        for (int j = 0; j < 5; j++) {
          int x = a + d * j;
          t[role[x]] = coord[x];
        }
        edges.push_back({t[4], t[0], t[1], t[2], t[3]});
      }
  uint64_t triples = 0;
  // For fixed x,y,z and sparse position p, blocked(p) is exactly the set
  // of positions forbidden in the last dense class by a crossing 5-AP.
  for (Mask x : c[0].possible)
    for (Mask y : c[1].possible) {
      Mask incidence[24][24] = {}, lut[24][4][64];
      for (const auto &e : edges)
        if ((x & bit(e.x)) && (y & bit(e.y)))
          incidence[e.sparse][e.z] |= bit(e.w);
      for (int p = 0; p < classes[s].length; p++)
        for (int chunk = 0; chunk < 4; chunk++) {
          Mask *col = lut[p][chunk];
          col[0] = 0;
          for (int j = 0; j < 6; j++)
            for (int m = 0; m < (1 << j); m++)
              col[(1 << j) + m] = col[m] | incidence[p][chunk * 6 + j];
        }
      for (Mask z : c[2].possible) {
        ++triples;
        auto blocked = [&](int p) {
          return lut[p][0][z & 63] | lut[p][1][z >> 6 & 63] |
                 lut[p][2][z >> 12 & 63] | lut[p][3][z >> 18 & 63];
        };
        Mask required = classes[s].required, first = 0;
        for (Mask t = required; t; t &= t - 1)
          first |= blocked(countr_zero(t));
        if (!compatible[first])
          continue;
        SparseSearch search{compatible};
        for (int p = 0; p < classes[s].length; p++)
          if (!(required & bit(p))) {
            Mask holes = blocked(p) | first;
            if (popcount(holes) <= last_holes && compatible[holes]) {
              search.position[search.size] = p;
              search.excluded[search.size++] = holes;
            }
          }
        if (!search.choose(0, sparse_size - popcount(required), required,
                           first))
          continue;
        Mask holes = 0;
        for (Mask t = search.result; t; t &= t - 1)
          holes |= blocked(countr_zero(t));
        auto it = find_if(c[3].possible.begin(), c[3].possible.end(),
                          [&](Mask v) { return !(v & holes); });
        if (it == c[3].possible.end())
          abort();
        Mask chosen[5] = {x, y, z, *it, search.result};
        cout << "WITNESS";
        for (int i = 1; i <= limit; i++)
          if (chosen[role[i]] & bit(coord[i]))
            cout << ' ' << i;
        cout << endl;
        return true;
      }
    }
  cout << "EXHAUSTED sparse " << s << " count " << sparse_size << " deficit";
  for (int i = 0; i < 5; i++)
    cout << ' ' << deficit[i];
  cout << " triples " << triples << endl;
  return false;
}

void initialize_classes(bool require_endpoints) {
  for (int r = 0; r < 5; r++) {
    auto &c = classes[r];
    c.id = r;
    for (int x = 1; x <= limit; x++)
      if (x % 5 == r) {
        if (require_endpoints && (x <= 2 || x >= 116))
          c.required |= bit(c.points.size());
        c.points.push_back(x);
      }
    c.length = c.points.size();
    c.cap = c.length - 7;
    for (int d = 1; 4 * d < c.length; d++)
      for (int a = 0; a + 4 * d < c.length; a++) {
        Mask ap = 0;
        for (int j = 0; j < 5; j++)
          ap |= bit(a + j * d);
        c.progressions.push_back(ap);
      }
    if (!patterns(c, 6, false).empty())
      abort();
  }
}

// If the sparse class has count points, the other four classes must fall
// short of their four local capacities by exactly budget points in total.
bool search_profiles(int s, int count, int required_size,
                     int selected_case = -1) {
  if (count < popcount(classes[s].required))
    return false;
  int budget = count - required_size;
  for (const auto &c : classes)
    if (c.id != s)
      budget += c.cap;
  if (budget < 0)
    return false;
  array<int, 5> deficits{};
  int next_case = 0;
  auto enumerate = [&](auto self, int r, int left) -> bool {
    if (r == 5) {
      if (left)
        return false;
      int id = next_case++;
      if (selected_case >= 0 && id != selected_case)
        return false;
      return check_case(s, count, deficits);
    }
    for (int d = 0; d <= (r == s ? 0 : left); ++d) {
      deficits[r] = d;
      if (self(self, r + 1, left - d))
        return true;
    }
    return false;
  };
  return enumerate(enumerate, 0, budget);
}

int main(int argc, char **argv) {
  // Positive control: the search must find a 68-element progression-free
  // set. The endpoint deduction for target 69 does not apply at size 68.
  if (argc == 2 && string_view(argv[1]) == "--control") {
    initialize_classes(false);
    return search_profiles(4, 3, 68) ? 0 : 1;
  }
  initialize_classes(true);
  if (argc == 3 || argc == 4) {
    int s = atoi(argv[1]), count = atoi(argv[2]);
    if (s < 0 || s > 4 || count < 0 || count > 5)
      return 2;
    return search_profiles(s, count, 69, argc == 4 ? atoi(argv[3]) : -1) ? 1
                                                                         : 0;
  }
  if (argc != 1)
    return 2;
  // Reflection x -> 118-x exchanges residues 0 with 3 and 1 with 2.
  for (int s : {0, 1, 4})
    for (int count = 0; count <= 5; count++)
      if (search_profiles(s, count, 69))
        return 1;
  cout << "Exhausted all residue classes of size at most five." << endl;
  return 0;
}
