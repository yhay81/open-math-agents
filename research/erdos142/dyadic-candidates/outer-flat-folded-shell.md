# A flat folded shell with a macroscopic slope

Let \(0<\epsilon<1/48\) and \(3\epsilon<a<1/16\). Put
\(s=2a/3\) and \(b=\sqrt{a/6-a^2}\). For \(k=-2,-1,0,1,2\) define
the following ordinary four-dimensional arithmetic progression:
\[
 x_k=(1/2+s+ka,\ 1/2-s+ka,\ 1/4+kb,\ 1/4-kb).
\]
Every coordinate is in the standard eroded interval
\(I_\epsilon=(0,2/3)\setminus[1/2-\epsilon,1/2+\epsilon]\).
Indeed \(2a+s<1/6\). The first two coordinates stay at distance at
least \(a/3>\epsilon\) from the seam, and \(b\le1/12\) gives a
margin of at least \(1/12\) for the final two.

The centred folded energy
\(E(x)=\sum_j(\{2x_j\}-1/2)^2\) is exactly constant on the five terms.
In a neighbourhood of the seam the individual energy equals
\(1/4-2|u|+4u^2\) at \(x=1/2+u\). For \(|k|=1,2\) the sum of all four
terms is therefore
\[
 1/2+8s^2-4a|k|+8(a^2+b^2)k^2
 =1/2+8s^2-4a|k|+(4a/3)k^2
 =1/2+8s^2-8a/3 .
\]
At \(k=0\) the same value follows from \(4s=8a/3\).
The hinge \(F(x)=\sum_j(x_j-1/2)_+\) takes the values
\((0,0,2a/3,2a,4a)\). The squared norm of the even displacement
\(x_0-x_{-2}\) is \(4a/3\).

For the usual uncentred folded energy, append the reversed trajectory
to obtain \(X_k=(x_k,x_{-k})\) in eight dimensions. The physical
coordinates form pairs symmetric about \(1/2\) or \(1/4\);
after folding, the fractional parts therefore have constant sum
four. Thus \(\sum_j(\{2X_{k,j}\}-c)^2\) is constant for *every*
fixed scalar centre \(c\). The hinge and the squared even displacement
are
\[
 F(X_k)=4a/3+(2a/3)k^2,\qquad
 \|X_0-X_{-2}\|^2=8a/3.
\]
In particular any allowed hinge width \(w>8\epsilon\), with
\(\epsilon<1/48\), accommodates such a progression by taking
\(a>3\epsilon\) sufficiently close to \(3\epsilon\). When
\(8\epsilon<w<1/6\), \(a\) may instead be taken arbitrarily close to
\(3w/8\) from below while obeying \(3\epsilon<a<1/16\);
the squared slope then approaches \(w\). A finer resolution on
the scalar energy does not strengthen the coarse \(O(w)\) conclusion.
In particular the five terms survive even a single exact energy level.

## Positioning the witness in central bins

The construction extends to arbitrary large \(d\) by appending
physical coordinates constant in \(k\). Their common hinge and energy
can be moved independently in a neighbourhood of the values typical
for a random point. The following argument covers the two standard centres.
Under the uniform law on \([0,2/3)\), write the means as \(\mu_F,\mu_E\)
for \(H(t)\) and \((\{2t\}-c)^2\). One has \(\mu_F=1/48\).
For the centres \(c=0,1/2\) used in the outer construction, take
\(n=\lfloor(d-8)/4\rfloor\) copies of a high coordinate
\(h\approx7/12\) and \(d-8-n\) copies of a low coordinate \(t\).
They contribute
\[
 F_{\rm add}=n(h-1/2),\qquad
 E_{\rm add}=n(2h-1-c)^2+(d-8-n)(2t-c)^2 .
\]
For target offsets \(F_{\rm add}=d\mu_F+o(d)\) this determines
\(h=7/12+o(1)\). For \(c=1/2\) one has \(\mu_E=5/54\) and the
required value of \((2t-1/2)^2\) converges to \(7/81\).
For \(c=0\) the true mean is \(7/27\), and the required
\((2t)^2\) converges to \(109/324\). Both targets admit a solution
strictly inside \((0,1/2)\) at positive distance from the cut.
These values also apply when the target is a central bin chosen
under an erosion of size \(o(1)\), by bounded convergence.
Thus a common width-\(w\) hinge interval and an arbitrarily thin
energy interval at any such central offsets are enough to contain
the witness. More generally any horizontal fibre of allowed
\((F,E)\)-pairs that contains \(f+\lambda\{0,1,4\}\) in this central
region admits the same construction when
\(2\epsilon<\lambda<1/24\).

The theorem tests gates depending on the two specified scalar
statistics. Multi-bin arithmetic rules can exclude this particular
three-value pattern. It gives no restriction on the integer extremal
function itself.
