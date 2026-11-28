# Independent audit of the cutoff and six-width upper certificate

Fix a lower offset interval $(0,1/2)$ and an upper offset interval $(0,h)$, $0\le h\le1/2$. All widths take values in $[-1,1]$. The following bound assumes the local, LL and LH linear inequalities throughout these height ranges, including rows involving zero-length angular slices. The two nonnegative upper arc lengths are $(P+V)/4$ and $(U+M)/4$. The lower length is $(L+W)/2$. [CubeJerry, original signed-width definitions and inequalities](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md)

Take $n$ divisible by four and a common phase $0<u<1$. Lower sample heights are $x_i=(i+u)/n$ for $0\le i<n/2$. Upper offsets are $z_j=(j+u)/n$ for $0\le j<H(u)$, where $H(u)=\lceil nh-u\rceil$. At equal-parity indices the LL target is $z_{(i+j)/2}$ and the LH target is $z_{n/4+(i+j)/2}$. In the latter formula the actual endpoint heights are $x_i,1/2+z_j$, and the upward midpoint solves $2s_y=x_i+(1/2+z_j)+1$. Both targets preserve $u$. Whenever the target index is below $H(u)$, the corresponding continuum inequality gives the row in the sampled LP. Unused endpoint pairs impose additional restrictions on actual profiles, so omitting their rows in an upper relaxation is valid.

If LL/LH hold only for almost every pair, one extra justification is needed because diagonal samples lie on null lines in the plane. Choose Lebesgue representatives of all width functions. A linear row holds at every pair of endpoint Lebesgue points whose target is also a Lebesgue point, with all heights interior. To see this, average the row over a small square centered at that pair. The two endpoint variables are uniform on intervals of length $2\varepsilon$. The midpoint variable has a triangular density at most $1/\varepsilon$ on an interval of length $2\varepsilon$. Each averaged coordinate therefore converges to its representative value. Use the expanded linear inequalities for each maximum. For almost every phase $u$, the finite list of sampled heights consists entirely of Lebesgue points, avoids all cell and cutoff endpoints, and satisfies the local inequalities as well.

Let $U_H$ be the certified LP upper in area units for $H$ upper samples. For fixed $u$, the actual objective density in the phase integral is the sum of the sampled angular widths divided by $n$. It is bounded by $U_{H(u)}$. Writing $nh=q+\theta$ with $0\le\theta<1$, there are $q+1$ upper samples for $u<\theta$ and $q$ for $u>\theta$. Fubini thus gives
$$
 A(h)\le (1-\theta)U_q+\theta U_{q+1}\le\max_{0\le H\le n/2}U_H .
$$
If $\theta=0$ only $U_q$ is used, also at $h=1/2$. The $H=0$ objective is at most $1/4$. The dependence of the dual vector on the phase count creates no interchange of optimization and integration.

The independent standard-Python verifier reads only the saved rational dual weights. It reconstructs the geometric rows by testing all endpoint pairs against the midpoint equation, checks index and sign validity, and computes
$$
 \frac{\sum_r b_r y_r+\sum_c|10^8 c_c-\sum_r A_{rc}y_r|}{4n\,10^8}
$$
in exact integers. Here $c_c=2$ for lower columns and $1$ for upper columns. Identical columns from a diagonal LL row contribute twice. The residual term bounds all possible signed widths because their absolute values are at most one. No primal optimum, solver status or decimal result is needed.

For $n=128$ all 65 cutoffs validate and the maximum is $7785124001/25600000000$, at discrete count $54$. For area at least $304097/10^6$, the phase-interpolated upper implies
$$
 \frac{88216539}{213333440}\le h\le\frac{12639371}{29769728}.
$$
These endpoints come from linear interpolation between counts 52 and 53, and between 54 and 55.

At $n=256$ all 129 cutoffs validate, with improved maximum $7784958539/25600000000=0.3040999429296875$ at count 107. Its excess over the explicit $(17-6\sqrt2)/28$ is about $2.849153\times10^{-6}$. The same area threshold $304097/10^6$ forces
$$
 \frac{160271083}{384173312}\le h\le\frac{11173857}{26445664}.
$$
 The true optimum may be attained at a different cutoff or approached only as a supremum. No assertion follows here about arc families that deactivate LL/LH rows at empty arcs, arbitrary upper-height supports, or other torus constructions.

To replay the saved certificates, run `python3 verify_six_width_duals.py ../candidate-session 128` from this directory. Use 256 as the final argument for the finer grid.

## Nested grid certificates

If a fine grid has $n=rm$ cells per unit, split its LP variables into the $r$ residue classes of cell indices modulo $r$. Within residue class $e$, lower and upper indices have the form $ri+e$. For LL and LH, when the two coarse indices have the same parity, the fine target is $rt+e$, where $t$ solves the coarse midpoint equation. Here $n/4=r(m/4)$ and $m$ is divisible by four. Thus every residue yields a feasible coarse LP vector. For $H=rq+s$ with $0\le s<r$, exactly $s$ residues have $q+1$ upper samples, and the others have $q$. The fine objective is the average of their coarse objectives, giving the certified upper
$$
 (1-s/r)U_{m,q}+(s/r)U_{m,q+1}.
$$
For $s=0$ only $U_{m,q}$ is used. Each direct fine dual can tighten the inherited upper for its count; missing fine duals can always use the inherited value. Applying the phase integral once more then covers every real cutoff.

Using all certificates at $m=256$ plus five direct fine counts at $n=512$ gives the global rational upper $1946228011/6400000000=0.30409812671875$. Its largest integer entry is at count 215. Use the independent verifier with arguments `../candidate-session 256 --refine 512` to replay the full bound.

Adding three direct duals at cutoffs 430, 431, 432 for n=1024 gives the global upper 7784889931/25600000000 = 0.3040972629296875, attained by the certificate envelope at count 431. For the packaged data use `python3 verify_six_width_duals.py cert 256 --refine 512 1024` from the directory containing this file.
