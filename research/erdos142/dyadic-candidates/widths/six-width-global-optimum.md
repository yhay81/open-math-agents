# The exact maximum of the measurable signed six-width model

For CubeJerry's original signed six-width model with lower heights $(0,1/2)$ and an upper offset interval $(0,h)$, the maximum area over all measurable widths and all $0\le h\le1/2$ is
$$
 E_*=\frac{17-6\sqrt2}{28}.
$$
The maximizing cutoff is unique and equals $h_*=(6+2\sqrt2)/21$. CubeJerry already constructed a feasible continuous profile of this area at this cutoff. The following upper bound allows arbitrary measurable profiles. It concerns the signed model with all its local and upward-midpoint rows, including rows at zero-length arcs. [Original construction and signed inequalities](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md)

## 1. Range of cutoffs and normalization

We use the certified common-phase LP bound as the outer cutoff reduction. That finite certificate shows any profile of area at least $30409709377719/10^{14}<E_*$ has
$$
 \frac{147097352633}{350464000000}\le h\le
 \frac{128697154981}{305584000000}.
$$
Reproduce the cutoff interval with `python3 verify_cutoff_band.py cert` after unpacking the [finite duals](README.md). Both endpoints lie strictly inside $[4197/10000,4212/10000]$. Outside that latter band the area is therefore strictly less than $E_*$. The remaining proof treats the continuous band.

The lower widths are $L,W$, and the upper widths are $P,U,V,M$. Sort the two right widths so that $P\le U$ and the two left widths so that $M\le V$. The two physical arc lengths stay nonnegative. Indeed the smaller right width now has the larger left partner, so its sum is at least its old sum. The smaller left width likewise has the larger right partner. The local and LL inequalities use the symmetric sum or maxima and still hold; the mixed source widths $P,M$ can only decrease. Pointwise area is unchanged.

After sorting, the five nontrivial rows are
$$
 \begin{array}{rl}
 L(x)+L(z)+U((x+z)/2)&\le1,\\
 W(x)+W(z)+V((x+z)/2)&\le1,\\
 M(z)+2L(x)+2U(1/4+(x+z)/2)&\le1,\\
 P(z)+2W(x)+2V(1/4+(x+z)/2)&\le1,\\
 P(t)+U(t)+2V(t)&\le2.
 \end{array}
$$
Each row is used only when both its arguments and target lie in their proper domains. We will also use $L+W\le1$ on lower heights, $P-U\le0$ and $M-V\le0$ on upper offsets. Four times the area is $2\int(L+W)+\int(P+U+M+V)$.

## 2. A family of continuum dual certificates

Fix $h\in[4197/10000,4212/10000]$. Write
$$
 m=\frac{h-2+\sqrt{7h^2-4h+4}}{3},\qquad c=h/2,\qquad v=(h-m)/2 .
$$
On this band $0<m<v<c<h<1/2$. Write $1_I$ for Lebesgue measure restricted to $I$. Define
$$
 \gamma=\tfrac12 1_{(0,m)}+1_{(m,v)},\quad
 u=\tfrac12 1_{(0,m)}+1_{(v,c)},\quad n=1_{(0,m)},\quad
 \alpha=1_{(c,h)},\quad\beta=1_{(m,h)} .
$$
In particular $|u|=|n|=m$, since $c=v+m/2$.

Use two symmetric LL measures $\ell,\omega$ on lower pairs $(x,z)$, with target $t=(x+z)/2$, and two mixed measures $\nu,\mu$ on a lower height $x$ and an upper offset $z$, with target $t=1/4+(x+z)/2$. Subscripts indicate the corresponding marginals. We need
$$
 \begin{aligned}
 \nu_z=n,\quad \mu_z=u,\qquad
 \ell_x+\nu_x=\omega_x+\mu_x=1_{(0,h)},\\
 \ell_t+2\nu_t=u+2\,1_{(c,h)},\qquad
 \omega_t+2\mu_t=2\,1_{(v,h)} .
 \end{aligned} \tag{1}
$$
Given these measures, integrate the five rows in the order printed above against $\ell,\omega,\nu,\mu,\gamma$. Add the order rows against $\alpha,\beta$, and the lower local row with weight 2 on $(h,1/2)$. The coefficient of each lower function is 2. The coefficients of $P,U,M,V$, respectively, are
$$ u+\gamma+\alpha,\quad \ell_t+2\nu_t+\gamma-\alpha,\quad n+\beta,\quad
 \omega_t+2\mu_t+2\gamma-\beta.$$
By (1) each is $1_{(0,h)}$. Since $\ell,\nu$ together have mass $h$ and likewise $\omega,\mu$, the total right side is $2(1/2-h)+2(v-m/2)+2h=1+2v-m$. Consequently
$$
 A(h)\le B(h):=\frac{1+2v-m}{4}
       =\frac{7+h-2\sqrt{7h^2-4h+4}}{12}.                     \tag{2}
$$

The function $h\mapsto\sqrt{7h^2-4h+4}$ has strictly positive second derivative. The unique critical point of $B$ in the band satisfies $14h-4=\sqrt{7h^2-4h+4}$, giving $h=h_*$. Substitution yields $B(h_*)=E_*$. Thus (2) proves the maximum and uniqueness of the cutoff.

## 3. Interval couplings for the dual

In the $L$ system, first place the measure $u$ on the diagonal $x=z=t$ of $\ell$. It suffices to solve the following two problems. Construct a symmetric measure with the specified common marginal for endpoints $X,Y$ and the specified marginal for their sum $S=X+Y$:
$$
 \begin{array}{c|l|l}
 &\text{marginal of either endpoint}&\text{marginal of the sum}\\ \hline
 L &\tfrac12 1_{(0,m)}+1_{(m,v)}+1_{(c,h)}+1_{(1/2,\,1/2+m)}
      &1_{(h,\,2h)}\\[2pt]
 W &1_{(0,h)}+\tfrac12 1_{(1/2,\,1/2+m)}+1_{(1/2+v,\,1/2+c)}
      &1_{(2v,\,2h)} .
 \end{array}                                                     \tag{3}
$$
Because $S\le2h<1$, two upper endpoints cannot occur together. A lower/lower pair gives an LL row. When $X$ is lower and $Y$ upper, the pair $(x,z)=(X,Y-1/2)$ gives a mixed row with target $S/2$; the reverse orientation contributes equally. This verifies exactly the factors 2 and the marginals in (1). All endpoint and target marginals are absolutely continuous. If the original width inequalities are given only for almost every pair of heights, choose Lebesgue representatives. Averaging a row over small squares makes it valid whenever its endpoints and its target are Lebesgue points. The midpoint marginal of a square has a triangular density bounded by a constant times the reciprocal of the side length, which justifies the differentiation step. This proves the integrated inequalities even for singular couplings.

A basic coupling uses three intervals $(a,b),(c',d),(e,f)$. If their centers satisfy $a+b+c'+d=e+f$ and their three positive lengths satisfy the triangle inequalities, choose vectors $A,B$ with lengths equal to the first two half-widths and with $\lVert A+B\rVert$ equal to the third half-width. For uniform $Z$ on the unit sphere in $\mathbb R^3$, every $T\cdot Z$ is uniform on $[-\lVert T\rVert,\lVert T\rVert]$ by the area of spherical zones. The two projections $A\cdot Z,B\cdot Z$ therefore have sum uniform on the required interval after restoring all three centers. Randomly interchange the endpoint labels for a symmetric measure. This also covers equality in a triangle inequality.

The JSON certificates combine finitely many such interval couplings with positive masses. The left and right bands use 19 and 22 couplings for $L$, and 22 and 23 couplings for $W$, respectively. The next section verifies simultaneously for every real parameter the geometric facts, the positivity, and the exact marginal identities required by (3).

## 4. Exact arithmetic and replay

Set $t=m/h$. The relation $3m^2+(4-2h)m-2h^2=0$ gives
$$
 d(t)=2+2t-3t^2,\qquad h=4t/d(t),\qquad m=4t^2/d(t).
$$
On the enclosing band $d(t)>0$ and $h$ is strictly increasing in $t$. The value corresponding to $h_*$ is $t_*=3\sqrt2-4$, the positive root of $t^2+8t-2$. For each interval endpoint in the JSON, the displayed rational triple $(a,b,c)$ denotes $a+bh+cm$. The verifier scales the entire physical coordinate axis by $d(t)$, so the endpoint polynomial is $a d(t)+4bt+4ct^2$. In these scaled coordinates the target measures still have their stated piecewise constant densities. Dividing back down and rescaling the total mass by $1/d(t)$ gives (3) in the original coordinates.

For each side and each system, the JSON supplies a common denominator polynomial $D$ and a mass numerator $W_i$ for each interval triple. The independently checked identities are the following.

- The three center polynomials satisfy the required identity. All three widths are positive, and all three triangle differences are nonnegative.
- $W_i/D$ is strictly positive throughout the indicated open band.
- If the first two widths are $\lambda_1,\lambda_2$ and the sum width is $\lambda_3$, an atom contributes a jump of $+W_i/(2\lambda_1)$ at the first left endpoint and the negative of that at its right endpoint, and similarly for the second interval. Its sum-marginal jumps have magnitude $W_i/\lambda_3$. All divisions here are exact polynomial divisions. The verifier adds these jumps as polynomials at every symbolic endpoint and compares them with $D$ times the prescribed piecewise density jumps in (3). Thus it establishes polynomial identities, regardless of whether two symbolic endpoints happen to coincide for some parameter.

Every sign is verified over a whole interval. Strip each factor $t^2+8t-2$, whose sign on either side of $t_*$ is known. For the residual polynomial $p$ on a rational enclosing interval $[a/k,b/k]$, form
$$
 k^{\deg p}(1+y)^{\deg p}p((a+by)/(k(1+y))).
$$
The integer coefficients have one strict sign, with rational bisection allowed if needed. This certifies that sign on the entire interval, including endpoints. The left enclosure is $[0.2422,0.242641]$, and the right enclosure is $[0.242640,0.24314]$. Exact endpoint arithmetic checks their coverage of all $h$ required above.

To replay the new continuum part, keep the two files in the same directory and run

    python3 verify_six_width_global.py

The script uses the standard library and checks four families of identities directly from six-width-global-couplings.json. The earlier common-phase calculation supplies the outer cutoff statement in Section 1.

At $t=t_*$ some parametrizations may degenerate. Truncating any feasible profile at $h_*$ to $h'<h_*$ preserves all constraints and removes area at most $(h_*-h')/2$, since the two local inequalities imply $P+U+M+V\le2$. Sending $h'$ upwards in (2) proves the same sharp upper at $h_*$ itself. There is also a direct fixed-cutoff certificate over $\mathbb Q(\sqrt2)$.

An independent exact implementation uses rational interpolation to verify the marginal identities and Taylor bounds on whole intervals to certify signs. Run `python3 check_transport_continuum.py` next to the coupling data. [Independent verifier](check_transport_continuum.py)
