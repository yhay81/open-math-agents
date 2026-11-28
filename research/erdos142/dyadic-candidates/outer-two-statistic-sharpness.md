# The outer cost for arbitrary joint gates in the standard hinge and folded energy

Let \(I_\epsilon=(0,2/3)\setminus[1/2-\epsilon,1/2+\epsilon]\),
\(0\le\epsilon<1/12\), and write \(P_\epsilon\) for the uniform
product probability on \(I_\epsilon^d\). Take either \(c=0\) or
\(c=1/2\) and put
\[
 F(x)=\sum_i(x_i-1/2)_+,\qquad
 E(x)=\sum_i(\{2x_i\}-c)^2.
\]
For an arbitrary Borel set \(A\subset\mathbb R^2\) take the full
preimage \(S=\{x\in I_\epsilon^d:(F(x),E(x))\in A\}\). Suppose
every modular five-term progression in \(S\) has
\(\|x_2-x_0\|_2^2\le\eta\) in its ordinary representatives.
There are absolute constants \(C,b>0\) such that
\[
 |S|\le C(2/3)^d\{d^{-3/2}+\eta/\sqrt d+e^{-bd}\}.
\]
For squared-slope thresholds much smaller than \(1/d\), the theorem caps
the fraction of central energy targets that these two statistics can
retain at the order of the original outer factor \(d^{-3/2}\).
The separate energy label cost is retained in the following stronger
statement. For each fixed \(K_0>0\) and all sufficiently small
\(\epsilon\le10^{-10}\), let \(K\) be any Borel subset of the band
\[
 |e-d\mu_{E,\epsilon}|\le K_0\sqrt d,\qquad
 \mu_{E,\epsilon}=\mathbb E_{I_\epsilon}(\{2x\}-c)^2.
\]
Then
\[
 P_\epsilon(S,\ E\in K)
 \le C_{K_0}\big((\epsilon+\eta)/\sqrt d+e^{-bd}\big)
        P_\epsilon(E\in K).
\]
In particular \(K\) may be a union of arbitrarily thin energy bands,
with arbitrarily small measure. Both results concern a set specified
solely by these two statistics. They allow arbitrary dependence of
the permitted hinge values on the energy. They do not impose closure
under midpoints, shifts, or interpolation on \(A\).

## A flat energy with exactly two hinge values

Use the eight-coordinate construction in
[outer-flat-folded-shell.md](outer-flat-folded-shell.md) with
\(3\epsilon<a<1/16\), \(s=2a/3\) and \(b_0^2=a/6-a^2\).
In detail use, for \(k=-2,-1,0,1,2\),
\[
 x_k=(1/2+s+ka,1/2-s+ka,1/4+kb_0,1/4-kb_0),\quad
 X_k=(x_k,x_{-k}).
\]
Along this ordinary progression the folded energy is constant for
both choices of \(c\). The hinge equals \(2s+sk^2\). Append a ninth
circle coordinate equal to \(1/2+s\) for even \(k\) and \(s\) for
odd \(k\), forming a genuine modular arithmetic progression. This
coordinate stays in the eroded mask and its folded value is constant.
The completed block has at its five times
\[
 E=e_B,\qquad
 F=\frac{3\delta}{4}+\delta(1,0,0,0,1),\qquad
 \|x_2-x_0\|_2^2=\delta,\qquad
 \delta=4s=8a/3\in(8\epsilon,1/6).
\]
The vector of indicators is indexed in increasing time order. An
arbitrary number of these blocks may be concatenated using the same
five time indices.

## Simultaneous placement of both requested points

Write \(\zeta=10^{-6}\),
\(\mu_F=1/48\), and \(\mu_E=7/27\) for \(c=0\), \(\mu_E=5/54\)
for \(c=1/2\). These are the one-coordinate untrimmed means.
Take \(d\ge10^6\), \(\epsilon\le10^{-10}\), and arbitrary values
\[
 |f-d\mu_F|\le\zeta d,\quad
 |f+\delta-d\mu_F|\le\zeta d,\quad
 |e-d\mu_E|\le\zeta d,\qquad \delta>8\epsilon .
\]
We construct a single progression for which the only statistic pairs
are \((f,e)\) and \((f+\delta,e)\) and whose squared even slope
is exactly \(\delta\).

Take \(t=\lfloor8\delta\rfloor+1\) blocks of equal amplitude
\(\delta/t\). This is strictly below \(1/6\), since \(t>8\delta\).
If \(\delta<1/8\) its value is \(\delta\). Otherwise
\(t\le16\delta\) gives \(\delta/t\ge1/16>8\epsilon\).
The blocks use \(B=9t\) coordinates, with
\(B/d\le144\zeta+9/d<0.000154\). Their lower hinge value is
\(3\delta/4\), and their common energy \(e_B\) lies in \([0,B]\).
Take \(n=\lfloor(d-B)/4\rfloor\) constant coordinates at the high
level \(h=1/2+(f-3\delta/4)/n\). The remaining \(l=d-B-n\)
constant coordinates are all set to the same low value \(u\) solving
\[
 (2u-c)^2 = [e-e_B-n(2h-1-c)^2]/l .
\]
For the stated numerical ranges \(0.2499<n/d\le0.25\),
\(0.7498<l/d<0.7501\), and \(0.583<h<0.584\).
The right side is between \(0.33\) and \(0.35\) if \(c=0\),
or between \(0.085\) and \(0.088\) if \(c=1/2\).
Taking the positive square root gives a low coordinate strictly
inside \((0,1/2-\epsilon)\), with a common positive margin.
The high coordinates are strictly inside \((1/2+\epsilon,2/3)\).
This proves the asserted placement at every point of the stated
closed central box, including its boundary.

Consequently for each fixed central \(e\), the part of its horizontal
fibre in the central hinge interval has diameter at most
\(\tau=\max(8\epsilon,\eta)\). Indeed any strictly larger difference
supplies the two-point witness. Attainment of an endpoint of the fibre
is immaterial. The two points themselves suffice.

## Conditioned small intervals for the hinge

The law of \((F,E)\) from two independent physical coordinates
contains a fixed positive multiple of the uniform law on an
axis-aligned rectangle, uniformly for \(\epsilon\le10^{-10}\).
Use one high coordinate \(1/2+v\), \(0.075<v<0.085\), and one low
coordinate \(u\). Their statistics are
\((v,(2v-c)^2+(2u-c)^2)\).
For every \(v\) in that interval and every energy in
\((0.40,0.41)\) if \(c=0\), or in \((0.17,0.18)\) if \(c=1/2\),
the positive square root gives an interior low preimage.
The Jacobian in \(u\) has absolute value \(4|2u-c|\le4\).
The input probability density is at least one, so the pushforward
dominates \(1/4\) times planar Lebesgue measure on this rectangle.

Independently couple the first \(\lfloor d/4\rfloor\) coordinate
pairs as a mixture with this marked uniform rectangle contributing a
fixed probability \(p>0\). The unused half of the coordinates is
independent. Except on an event \(D\) of probability \(e^{-bd}\),
at least \(bd\) pairs are marked, by a binomial tail bound.
Conditional on the marks, on all unmarked pair outcomes, on all unused
coordinates, and on the energy components of the marked pairs, the
remaining hinge contributions are independent uniforms on the same
fixed interval. Their sum has a density at most \(C/\sqrt d\).
For example Fourier inversion of the power of the sinc function
gives this bound by a Gaussian estimate near zero, a strict
contraction on compact annuli, and the reciprocal linear tail.
Thus, at each central energy, membership in a central horizontal
fibre of diameter at most \(\tau\) costs at most \(C\tau/\sqrt d\)
on the good marking event. This step works for arbitrary Borel
fibres and does not require selecting their endpoints measurably.

For the unconditional result, the two one-coordinate means under
erosion differ from their untrimmed limits by at most \(3\epsilon\),
as each statistic lies in \([0,1]\). Hoeffding's inequality bounds
the probability of leaving either central interval by \(e^{-bd}\).
It follows that \(P_\epsilon(S)\le C\tau/\sqrt d+Ce^{-bd}\).
Multiply by \((2/3-2\epsilon)^d\le(2/3)^de^{-3d\epsilon}\)
and use \(\sup_{s\ge0}s e^{-3ds}=1/(3ed)\). For
\(\epsilon>10^{-10}\) the retained box itself already has an
exponentially small relative volume. Enlarging constants handles
the finitely many dimensions below the displayed threshold.

## Relative conditioning for arbitrarily thin energy targets

For clarity, let \(p_d(e)\) denote the scalar density of \(E\).
On \(|e-d\mu_{E,\epsilon}|\le K_0\sqrt d\), one has
\(p_d(e)\ge c_{K_0}/\sqrt d\), uniformly in \(\epsilon\le10^{-10}\)
for all sufficiently large \(d\). Here is a direct local central
limit argument. The one-coordinate characteristic function is a
bounded sum of integrals of \(e^{it u^2}\) on intervals, with uniform
normalization. The integrals are \(O(|t|^{-1/2})\) since
\(\int_0^R e^{iu^2}du\) is bounded uniformly in \(R\) by integration
by parts away from zero. On any fixed compact annulus the absolute
characteristic function satisfies
\( |\phi(t)|\le\rho<1 \), uniformly by compactness and positivity
of the density on a fixed interval. At zero the centred Taylor
expansion is \(1-\sigma^2t^2/2+O(|t|^3)\), with variance bounded
above and away from zero uniformly. Split the Fourier inversion
integral into these three ranges after scaling by \(\sqrt d\).
The normalized density differs uniformly by \(o(1)\) from the
Gaussian density with variance \(\sigma^2\), giving the bound.

The density of the sum of only two scalar energies is uniformly
bounded. A single energy has density at most \(C/\sqrt y\) on
\(0<y<1\), by the square map and its bounded number of preimages.
The convolution bound is \(C^2\int_0^zdy/\sqrt{y(z-y)}=\pi C^2\).
Hence the measure of the bad marking event jointly with energy
in \(de\) has density at most \(Ce^{-bd}\), by the unused
independent coordinates. For atypical hinge values split the
dimensions into two halves. If the total hinge deviates by
\(\zeta d\) from its untrimmed mean, a half deviates from its
own eroded mean by at least \(\zeta d/4\).
Each such event has probability \(Ce^{-bd}\); two independent
energies in the opposite half give the same bounded-density
estimate. Dividing both exceptional densities by the central
lower bound on \(p_d(e)\) gives conditional failure probability
\(Ce^{-b'd}\). The considered \(K_0\sqrt d\) central energy band
is contained in the earlier \(\zeta d\) band for large \(d\).
On the good event the marked independent hinge uniforms give the
same interval bound even after fixing the energy. Integration over
the arbitrary target \(K\) proves the relative estimate.

This is a limitation on the two statistics and their associated
small-slope criterion. The integer extremal function can also be
studied with different observables, supports, or non-universal
transfer criteria.
