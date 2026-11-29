"""Verify finite witnesses for leaving the full-column plateau. The interval starts at zero."""

EXAMPLES = [
    (17, 7, [4, 39, 54, 70, 120, 176]),
    (23, 9, [8, 26, 30, 51, 140, 144, 231, 418]),
    (31, 11, [8, 66, 130, 189, 253, 255, 280, 288, 475, 870]),
    (53, 20, [10, 120, 176, 220, 230, 231, 280, 377, 378, 490, 532, 546, 700, 799, 1116, 1224, 1440, 1591, 2132]),
    (101, 34, [10, 132, 310, 336, 510, 518, 630, 828, 840, 930, 936, 1230, 1235, 1632, 1638, 1728, 1824, 1827, 1846, 1848, 1944, 2425, 2450, 2544, 2640, 2739, 3139, 3538, 4042, 4158, 4661, 5963, 7200]),
    (127, 40, [36, 405, 516, 660, 672, 780, 904, 927, 1173, 1541, 1664, 1911, 2052, 2054, 2170, 2185, 2300, 2420, 2436, 2574, 2670, 2706, 2806, 2950, 3080, 3330, 3337, 3589, 3815, 4080, 4464, 5355, 5724, 6000, 6741, 6860, 6862, 8383, 12600]),
    (251, 78, [42, 320, 516, 548, 1278, 1309, 1564, 2030, 2286, 2314, 2316, 2771, 2774, 3300, 4032, 4080, 4326, 4578, 4836, 5056, 5346, 5814, 5850, 6068, 6336, 6534, 6806, 7056, 7560, 7595, 7788, 8056, 8080, 8586, 8604, 8832, 9815, 10810, 11340, 13559, 13625, 14338, 15128, 15568, 15573, 15879, 16113, 17072, 17646, 17864, 18396, 18612, 19367, 22089, 22374, 22610, 22880, 25109, 27880, 28165, 29884, 31400, 32200, 32899, 33948, 37411, 39159, 39960, 40194, 40222, 40443, 40683, 44460, 50250, 51027, 52210, 55527]),
]

def check(prime, offset, points):
    assert prime > 2 and all(prime % k for k in range(2, int(prime**0.5)+1))
    length = prime*(prime-1) + offset
    mandatory = set(range(1, offset))
    representatives = {point % prime for point in points}
    assert len(representatives) == len(points) and representatives <= mandatory
    holes = set(range(prime, length, prime)) | set(points) | (mandatory-representatives)
    assert len(holes) == prime+offset-2 and all(0 <= x < length for x in holes)
    free = (1 << length)-1
    for x in holes:
        free ^= 1 << x
    # Intersect shifted bitsets by repeated doubling. A surviving bit is an AP start.
    for step in range(1, (length-1)//(prime-1)+1):
        run, span = free, 1
        for bit in bin(prime)[3:]:
            run &= run >> (step*span)
            span *= 2
            if bit == '1':
                run &= free >> (step*span)
                span += 1
        assert span == prime and run == 0, (prime, step)
    print(f'p={prime}, s={offset}, N={length}: {len(holes)} holes, r >= {length-len(holes)}')


if __name__ == '__main__':
    for example in EXAMPLES:
        check(*example)
