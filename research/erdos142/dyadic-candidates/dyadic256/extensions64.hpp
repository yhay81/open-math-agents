struct Rule64 {
  U l, r;
};
struct Trigger {
  U needed, off;
};
struct Check {
  int k, target;
  std::array<int, 65> ranks{};
  std::array<uint8_t, 65536> small{};
  std::array<std::vector<Rule64>, 64> rows;
  std::array<std::vector<Trigger>, 64> fires;
  std::array<U, 64> one{};
  U left;
  long long found = 0, nodes = 0, root = 0;
  std::vector<W> output;
  bool reflect;
  Check(int k, int target, const std::array<int, 65> &caps, bool reflect)
      : k(k), target(target), ranks(caps), reflect(reflect) {
    std::vector<unsigned> shortEdges;
    for (int d = 1; (k - 1) * d < 16; d++)
      for (int x = 0; x + (k - 1) * d < 16; x++) {
        unsigned e = 0;
        for (int t = 0; t < k; t++)
          e |= 1u << (x + t * d);
        shortEdges.push_back(e);
      }
    for (unsigned s = 0; s < 65536; s++) {
      unsigned line = 0;
      for (auto e : shortEdges)
        if ((e & s) == e) {
          line = e;
          break;
        }
      if (!line)
        small[s] = std::popcount(s);
      else
        for (unsigned q = line; q; q &= q - 1)
          small[s] = std::max(small[s], small[s ^ (q & -q)]);
    }
    for (int i = 0; i < 64; i++)
      for (int d = 1; (k - 1) * d <= 64 + i; d++) {
        Rule64 r{};
        for (int j = 1; j < k; j++) {
          int x = 64 + i - j * d;
          if (x < 64)
            r.l |= bit(x);
          else
            r.r |= bit(x - 64);
        }
        rows[i].push_back(r);
      }
  }
  int cap(U a) {
    return small[a & 65535] + small[(a >> 16) & 65535] +
           small[(a >> 32) & 65535] + small[a >> 48];
  }
  void dfs(U chosen, U rem, int need) {
    nodes++;
    if (!need) {
      found++;
      W w = W(left) | (W(chosen) << 64);
      output.push_back(w);
      if (reflect)
        output.push_back(reverse128(w));
      return;
    }
    if (std::popcount(rem) < need || cap(rem) < need)
      return;
    int i = std::countr_zero(rem);
    if (ranks[64 - i] < need)
      return;
    rem ^= bit(i);
    U next = rem & ~one[i];
    for (auto e : fires[i])
      if ((chosen & e.needed) == e.needed)
        next &= ~e.off;
    dfs(chosen | bit(i), next, need - 1);
    dfs(chosen, rem, need);
  }
  void fixed(U a) {
    left = a;
    U available = ~U(0);
    for (int i = 0; i < 64; i++) {
      fires[i].clear();
      one[i] = 0;
      for (auto e : rows[i])
        if (!e.r && (e.l & a) == e.l) {
          available ^= bit(i);
          break;
        }
    }
    std::array<std::vector<U>, 9> acts;
    for (int i = 0; i < 64; i++)
      if (available & bit(i))
        for (auto e : rows[i])
          if (e.r && (a & e.l) == e.l && (e.r & ~available) == 0) {
            U q = e.r | bit(i);
            acts[std::popcount(q)].push_back(q);
            int x = 63 - std::countl_zero(e.r);
            U earlier = e.r ^ bit(x);
            if (!earlier)
              one[x] |= bit(i);
            else
              fires[x].push_back({earlier, bit(i)});
          }
    for (int z = 0; z < 2; z++) {
      U used = ~available;
      int holes = std::popcount(used);
      for (int sz = 2; sz <= k; sz++) {
        auto &v = acts[sz];
        if (z)
          std::reverse(v.begin(), v.end());
        for (U e : v)
          if (!(used & e)) {
            used |= e;
            holes++;
          }
      }
      if (64 - holes < target) {
        root++;
        return;
      }
    }
    dfs(0, available, target);
  }
};
