"""Replay by explicit arithmetic progressions in one-based coordinates."""

parent = int("2f7836bd81c52156e73cab73de45bdef", 16)
for n, expected in [(120, 68), (122, 70), (123, 71), (124, 72), (125, 72), (126, 73)]:
    width = (1 << n) - 1
    mask = max(((parent >> j) & width for j in range(127 - n)), key=int.bit_count)
    selected = {i + 1 for i in range(n) if mask & 1 << i}
    assert len(selected) == expected
    count_progressions = 0
    for d in range(1, (n - 1) // 4 + 1):
        for a in range(1, n - 4 * d + 1):
            count_progressions += 1
            assert not all(a + j * d in selected for j in range(5))
    print(f"n={n} count={expected} tested={count_progressions} mask={mask:x}")
