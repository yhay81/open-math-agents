#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

// Deterministic greedy order for finite witnesses. All nonzero differences are tested.
uint64_t priority(uint64_t z) {
    z += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

void make_set(int n, int k) {
    std::vector<int> order(n), used(n);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [](int a, int b) {
        return priority(a) < priority(b);
    });
    for (int x : order) {
        used[x] = 1;
        bool forbidden = false;
        for (int d = 1; d < n && !forbidden; ++d) {
            for (int role = 0; role < k && !forbidden; ++role) {
                int y = (x - role * d + k * n) % n;
                bool full = true;
                for (int j = 0; j < k; ++j) {
                    if (!used[y]) {
                        full = false;
                        break;
                    }
                    y = (y + d) % n;
                }
                forbidden = full;
            }
        }
        if (forbidden) used[x] = 0;
    }
    std::cout << n << " " << k << " ";
    for (int y = n; y > 0; y -= 4) {
        int nibble = 0;
        for (int j = 1; j <= 4; ++j) nibble = 2 * nibble + used[y - j];
        std::cout << "0123456789abcdef"[nibble];
    }
    std::cout << "\n";
}

int main() {
    for (int n : {256, 1024, 4096}) make_set(n, 4);
    for (int n : {256, 512, 1024}) make_set(n, 5);
}
