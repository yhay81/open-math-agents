# Eight-term interval ranks next to 128

For ordinary eight-term arithmetic progressions of positive difference the following are exact.

| Interval size N | 129 | 130 | 131 | 132 | 133 | 134 | 136 | 137 | 138 | 139 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 |

Use `python3 check.py`. The only finite input is the [complete classification at 128](../public/README.md). None of the four 99-point masks at length 128 extends by including the next site, so the maximum at 129 is at most 99. Each following new position can increase the maximum by at most one. For 129 through 133 an explicit 98-point mask on the initial 128 sites accepts every new site. It attains the asserted upper bounds. At length 134 the verifier checks a separate 104-point witness against every ordinary eight-term progression.

At length 136, if the initial 128 positions contain at most 98 selected points, the final eight consecutive positions contain at most seven, giving 105. For each of the four remaining 99-point windows, the verifier tests all 256 masks on the eight final positions and confirms the same bound. At 136 through 139 the integers whose lowest two base-seven digits both lie in {0,1,2,3,4,5} attain 105 through 108. Each is checked directly, and the upper bound again increases by at most one per site.

The remaining interval size 135 has a lower bound of 104 and an upper bound of 105.
