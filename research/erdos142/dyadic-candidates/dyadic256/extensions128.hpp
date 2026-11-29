struct Rule128 {
  W left, right;
};
struct Solver {
  int k, target;
  long long nodes = 0, hits = 0, closedRoot = 0;
  std::array<int, 129> rank{};
  std::array<std::vector<Rule128>, 128> all;
  std::array<std::vector<W>, 128> tail;
  W left = 0;
  Solver(int k, int t, const std::array<int, 65> &caps, int maximum)
      : k(k), target(t) {
    std::copy(caps.begin(), caps.end(), rank.begin());
    for (int n = 65; n <= 128; n++) {
      rank[n] = maximum;
      for (int j = 1; j < n; j++)
        rank[n] = std::min(rank[n], rank[j] + rank[n - j]);
    }
    for (int i = 0; i < 128; i++) {
      int last = 128 + i;
      for (int d = 1; (k - 1) * d <= last; d++) {
        Rule128 e{};
        for (int j = 1; j < k; j++) {
          int x = last - j * d;
          if (x < 128)
            e.left |= bit128(x);
          else
            e.right |= bit128(x - 128);
        }
        all[i].push_back(e);
      }
    }
  }
  bool rec(int i, int n, W cur, W remaining) {
    ++nodes;
    if (n + rank[128 - i] < target || n + pop(remaining) < target)
      return false;
    if (n == target) {
      hits++;
      return true;
    }
    if (i == 128)
      return false;
    if (!(remaining & bit128(i)))
      return rec(i + 1, n, cur, remaining);
    W rem = remaining ^ bit128(i);
    bool take = true;
    for (W e : tail[i])
      if ((e & cur) == e) {
        take = false;
        break;
      }
    if (take && rec(i + 1, n + 1, cur | bit128(i), rem))
      return true;
    return rec(i + 1, n, cur, rem);
  }
  bool fixed(W l) {
    left = l;
    W free = ~W(0);
    std::array<std::vector<W>, 9> residual;
    for (int i = 0; i < 128; i++) {
      tail[i].clear();
      for (auto e : all[i])
        if ((l & e.left) == e.left) {
          if (!e.right) {
            free ^= bit128(i);
            tail[i].clear();
            break;
          }
          tail[i].push_back(e.right);
        }
    }
    int missing = 128 - pop(free);
    for (int i = 0; i < 128; i++)
      if (free & bit128(i))
        for (W e : tail[i])
          if (!(e & ~free))
            residual[pop(e) + 1].push_back(e | bit128(i));
    for (int rev = 0; rev < 2; rev++) {
      W used = ~free;
      int holes = missing;
      for (int j = 2; j <= k; j++) {
        auto &rs = residual[j];
        if (rev)
          std::reverse(rs.begin(), rs.end());
        for (W e : rs)
          if (!(e & used)) {
            used |= e;
            holes++;
          }
      }
      if (128 - holes < target) {
        closedRoot++;
        return false;
      }
    }
    return rec(0, 0, 0, free);
  }
};
