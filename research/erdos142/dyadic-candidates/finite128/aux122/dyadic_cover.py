"""Exact finite covering bounds from OEIS A003004 and the certificates at 122 and 128."""
from heapq import heappop, heappush

# Entries r_5(1), ..., r_5(115) of A003004.
BASE = dict(enumerate((
    1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12,
    13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21,
    22, 22, 23, 24, 24, 25, 26, 27, 28, 28, 29, 30, 31, 32, 32,
    32, 32, 32, 33, 33, 34, 35, 35, 36, 36, 37, 38, 39, 40, 40,
    41, 42, 43, 44, 44, 45, 46, 47, 48, 48, 48, 48, 48, 48, 48,
    49, 50, 51, 52, 52, 53, 54, 55, 56, 56, 57, 58, 59, 60, 60,
    61, 62, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65,
    65, 65, 65, 66, 66, 66, 66, 67, 67, 67
), start=1))
AUX = {122: 72, 128: 76}


def residue_paths(bounds):
    # Minimize reduced cost, breaking ties by the actual interval length.
    limit, cost = 115, 67
    assert all(limit * v >= cost * n for n, v in bounds.items())
    distances = [None] * limit
    distances[0] = (0, 0)
    queue = [(0, 0, 0)]
    while queue:
        loss, length, r = heappop(queue)
        if (loss, length) != distances[r]:
            continue
        for n, v in bounds.items():
            residue = (r + n) % limit
            candidate = loss + limit * v - cost * n, length + n
            if distances[residue] is None or candidate < distances[residue]:
                distances[residue] = candidate
                heappush(queue, (*candidate, residue))
    return distances


def direct(bounds, end):
    upper = [0]
    for n in range(1, end + 1):
        upper.append(min(upper[n - k] + v for k, v in bounds.items() if k <= n))
    return upper


def test(bounds):
    distances = residue_paths(bounds)
    upper = direct(bounds, 4096)
    for n, actual in enumerate(upper):
        loss, length = distances[n % 115]
        if n >= length:
            assert 115 * actual == 67 * n + loss
    return distances, upper


old, short_old = test(BASE)
new, short_new = test(BASE | AUX)
end = max(length for distances in (old, new) for loss, length in distances)
assert pow(2, 44, 115) == 1 and all(pow(2, i, 115) != 1 for i in range(1, 44))
print("Largest representative length across both tables:", end)
print("First dyadic index covering that threshold:", (end - 1).bit_length())
for j in range(44):
    r = pow(2, j, 115)
    difference = old[r][0] - new[r][0]
    assert difference % 115 == 0
    if difference:
        print(f"j mod 44 = {j:2d}, 2^j mod 115 = {r:3d}, improvement = {difference // 115}")
print("At 128:", short_old[128], "to", short_new[128])
