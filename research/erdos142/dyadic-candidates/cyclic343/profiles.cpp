#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using Profile = std::array<int, 7>;
using DP = std::array<int, 43>;
constexpr Profile ex1 = {1, 1, 6, 6, 6, 6, 6}, ex2 = {1, 2, 5, 6, 6, 6, 6};
struct Check {
  std::vector<Profile> shapes;
  std::vector<int> weights;
  std::array<Profile, 7> choice;
  int target;
  std::set<unsigned> invalid;
  long long leaves = 0, reached = 0, pass = 0;
  std::array<DP, 8> dd{}, suffix{};
  Profile ts{};
  unsigned encode(Profile v) {
    unsigned k = 0;
    for (int x : v)
      k = k * 7 + x;
    return k;
  }
  Check(int t) : target(t) {
    std::ifstream in("forbidden.txt");
    std::string z;
    while (in >> z) {
      Profile v;
      for (int i = 0; i < 7; i++)
        v[i] = z[i] - '0';
      invalid.insert(encode(v));
    }
    if (invalid.size() != 35)
      std::abort();
    Profile zero{};
    make(zero, 0, 6);
    std::sort(shapes.begin(), shapes.end(), [](auto a, auto b) {
      int s = std::accumulate(a.begin(), a.end(), 0),
          t = std::accumulate(b.begin(), b.end(), 0);
      return s != t ? s > t : a > b;
    });
    for (auto v : shapes)
      weights.push_back(std::accumulate(v.begin(), v.end(), 0));
    for (auto &d : dd)
      d.fill(-100);
    dd[0][0] = 0;
    for (auto &d : suffix)
      d.fill(-100);
    suffix[7][0] = 0;
  }
  void make(Profile v, int k, int max) {
    if (k < 7) {
      for (int x = 0; x <= max; x++) {
        v[k] = x;
        make(v, k + 1, x);
      }
      return;
    }
    int s = std::accumulate(v.begin(), v.end(), 0);
    if (s < target - 216)
      return;
    Profile u = v;
    std::reverse(u.begin(), u.end());
    if (u[0] && (s > 32 || (s == 32 && u != ex1 && u != ex2) ||
                 invalid.count(encode(u))))
      return;
    shapes.push_back(v);
  }
  bool forbidden(int k, int need, int sum) {
    if (sum + suffix[k][need] <= 36)
      return false;
    if (k == 7) {
      if (need)
        std::abort();
      auto u = ts;
      std::sort(u.begin(), u.end());
      int w = std::accumulate(u.begin(), u.end(), 0);
      return (w == 32 && u != ex1 && u != ex2) || invalid.count(encode(u));
    }
    for (int x = 1; x <= 6; x++)
      if (need >= x && need - x >= 6 - k && need - x <= 6 * (6 - k)) {
        ts[k] = x;
        if (forbidden(k + 1, need - x, sum + choice[k][x - 1]))
          return true;
      }
    return false;
  }
  bool blocked32() {
    for (int i = 6; i >= 0; i--) {
      auto &d = suffix[i];
      d.fill(-100);
      for (int t = 7 - i; t <= 6 * (7 - i) && t <= 32; t++)
        for (int j = 1; j <= 6 && j <= t; j++)
          d[t] = std::max(d[t], suffix[i + 1][t - j] + choice[i][j - 1]);
    }
    for (int t = 32; t >= 29; t--)
      if (forbidden(0, t, 0))
        return true;
    return false;
  }
  void trace(int k, int next, int total) {
    for (int i = next; i < int(shapes.size()); i++) {
      int sum = total + weights[i];
      if (sum + (6 - k) * weights[i] < target)
        break;
      choice[k] = shapes[i];
      const auto &pp = dd[k];
      if (k == 6) {
        leaves++;
        int max = 0;
        for (int j = 1; j <= 6; j++)
          max = std::max(max, pp[33 - j] + choice[k][j - 1]);
        if (max > 36)
          continue;
        reached++;
        if (blocked32())
          continue;
        pass++;
        // Row ordering is by total size. Check domination directly rather than
        // trusting an externally supplied list of the surviving row-shape
        // multisets.
        int defect = 0;
        for (int r = 0; r < 7; r++)
          for (int j = 0; j < 7; j++) {
            int ideal = r < 4 ? (j == 6 ? 0 : 6) : 4;
            if (choice[r][j] > ideal)
              std::abort();
            defect += ideal - choice[r][j];
          }
        if (defect > 3)
          std::abort();
        continue;
      }
      auto &d = dd[k + 1];
      d.fill(-100);
      for (int t = k + 1; t <= 6 * (k + 1); t++)
        for (int j = 1; j <= 6 && j <= t; j++)
          d[t] = std::max(d[t], pp[t - j] + choice[k][j - 1]);
      trace(k + 1, i, sum);
    }
  }
};
int main() {
  Check c(225);
  c.trace(0, 0, 0);
  if (c.pass != 28 || c.reached != 145185 || c.leaves != 338323689)
    std::abort();
  std::cout << "target " << c.target << " tested " << c.leaves << " pass 33 "
            << c.reached << " pass all " << c.pass << std::endl;
}
