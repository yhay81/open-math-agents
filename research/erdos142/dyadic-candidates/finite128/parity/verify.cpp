#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Graph = std::array<Mask, 64>;

Mask bit(int i) { return Mask(1) << i; }
int first(Mask m) { return std::countr_zero(m); }

bool free5(Mask mask, int width) {
  for (int d = 1; 4 * d < width; ++d)
    if (mask & (mask >> d) & (mask >> (2 * d)) & (mask >> (3 * d)) &
        (mask >> (4 * d)))
      return false;
  return true;
}

std::vector<std::uint32_t> half_masks(int size) {
  std::vector<std::uint32_t> result;
  for (Mask holes = bit(32 - size) - 1; holes < bit(32);) {
    std::uint32_t points = ~std::uint32_t(holes);
    if (free5(points, 32))
      result.push_back(points);
    Mask smallest = holes & -holes;
    Mask next = holes + smallest;
    holes = next | (((next ^ holes) >> 2) / smallest);
  }
  return result;
}

struct Row {
  Mask even, odd;
};
std::vector<Row> make_rows() {
  std::vector<Row> rows;
  for (int d = 1; 4 * d < 128; ++d)
    for (int a = 0; a + 4 * d < 128; ++a) {
      Mask parity[2]{};
      for (int i = 0; i < 5; ++i) {
        int z = a + i * d;
        parity[z % 2] |= bit(z / 2);
      }
      if (parity[1])
        rows.push_back({parity[0], parity[1]});
    }
  return rows;
}

struct Opposite {
  std::array<std::vector<Mask>, 64> around;
  Graph compatible{};
  int required;
  Mask witness = 0;
  std::uint64_t nodes = 0;

  Opposite(const std::vector<Row> &rows, Mask fixed, int target)
      : required(target - std::popcount(fixed)) {
    for (int i = 0; i < 64; ++i)
      compatible[i] = ~bit(i);
    for (auto [left, right] : rows)
      if ((left & fixed) == left) {
        if (std::popcount(right) == 2) {
          int a = first(right), b = first(right & (right - 1));
          compatible[a] &= ~bit(b);
          compatible[b] &= ~bit(a);
        } else {
          for (Mask s = right; s; s &= s - 1)
            around[first(s)].push_back(right);
        }
      }
  }

  bool search(Mask candidates, Mask chosen, int count, const Graph &graph) {
    if (count == required) {
      witness = chosen;
      return true;
    }
    if (count + std::popcount(candidates) < required)
      return false;
    ++nodes;
    std::array<int, 64> order, upper;
    int size = 0, colors = 0;
    for (Mask todo = candidates; todo;) {
      ++colors;
      for (Mask group = todo; group;) {
        int v = first(group);
        Mask one = bit(v);
        order[size] = v;
        upper[size++] = colors;
        todo &= ~one;
        group &= todo & ~graph[v];
      }
    }
    for (int i = size - 1; i >= 0; --i) {
      if (count + upper[i] < required)
        break;
      int v = order[i];
      Mask one = bit(v);
      candidates &= ~one;
      Mask next = candidates & graph[v], selected = chosen | one;
      if (count + 1 + std::popcount(next) < required)
        continue;
      Graph child = graph;
      bool permitted = true;
      for (Mask e : around[v]) {
        if (e & ~(next | selected))
          continue;
        Mask left = e & ~selected;
        if (!left) {
          permitted = false;
          break;
        }
        if (std::has_single_bit(left))
          next &= ~left;
        else if (std::popcount(left) == 2) {
          int a = first(left), b = first(left & (left - 1));
          child[a] &= ~bit(b);
          child[b] &= ~bit(a);
        }
      }
      if (permitted && search(next, selected, count + 1, child))
        return true;
    }
    return false;
  }
};

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  int density = std::stoi(argv[1]), target = std::stoi(argv[2]);
  if (density < 40 || density > 44 || target < density || target > density + 64)
    return 2;
  std::array<std::vector<std::uint32_t>, 24> layers;
  for (int k = density - 22; k <= 23; ++k) {
    layers[k] = half_masks(k);
    std::cout << "half length 32, size " << k << ", count " << layers[k].size()
              << '\n';
  }
  if (!layers[23].empty())
    return 3;
  const auto rows = make_rows();
  std::uint64_t pairs = 0, sides = 0, nodes = 0;
  for (int k = density - 22; k <= 22; ++k) {
    for (auto a : layers[k])
      for (auto b : layers[density - k]) {
        ++pairs;
        Mask even = a | (Mask(b) << 32);
        if (!free5(even, 64))
          continue;
        ++sides;
        Opposite other(rows, even, target);
        if (other.search(~Mask(0), 0, 0, other.compatible)) {
          std::cout << "WITNESS";
          for (int i = 0; i < 128; ++i)
            if ((i % 2 ? other.witness : even) & bit(i / 2))
              std::cout << ' ' << i + 1;
          std::cout << '\n';
          return 0;
        }
        nodes += other.nodes;
      }
  }
  std::cout << "EXHAUSTED target " << target << ", parity " << density
            << ", pairs " << pairs << ", admissible sides " << sides
            << ", nodes " << nodes << '\n';
}
