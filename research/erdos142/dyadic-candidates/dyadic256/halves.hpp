class HalfIntervals {
  std::array<int, 65> rank{};
  std::array<std::vector<Mask>, 64> predecessors;
  std::vector<Mask> solutions;

  bool extend(int pos, int count, Mask chosen, int length, int target,
              bool once) {
    if (pos && count + rank[length - pos] < target)
      return false;
    if (pos == length) {
      if (count != target)
        return false;
      solutions.push_back(chosen);
      return once;
    }
    if (count < target) {
      bool allowed = true;
      for (Mask required : predecessors[pos]) {
        if ((chosen & required) == required) {
          allowed = false;
          break;
        }
      }
      if (allowed && extend(pos + 1, count + 1, chosen | (Mask(1) << pos),
                            length, target, once))
        return true;
    }
    return extend(pos + 1, count, chosen, length, target, once);
  }

public:
  HalfIntervals(int k) {
    for (int pos = 0; pos < 64; ++pos) {
      for (int d = 1; (k - 1) * d <= pos; ++d) {
        Mask m = 0;
        for (int j = 1; j < k; ++j)
          m |= Mask(1) << (pos - j * d);
        predecessors[pos].push_back(m);
      }
    }
    for (int n = 1; n <= 64; ++n) {
      solutions.clear();
      rank[n] = rank[n - 1] + extend(0, 0, 0, n, rank[n - 1] + 1, true);
    }
    if (rank[64] != (k == 8 ? 51 : 50))
      std::abort();
  }

  const std::array<int, 65> &ranks() const { return rank; }

  std::vector<Mask> catalogue(int k) {
    solutions.clear();
    extend(0, 0, 0, 64, k, false);
    return solutions;
  }
};
