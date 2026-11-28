# Local proof for the terminal block with angular half-width up to 1/16

The public-facing Lean source is `OptimalTerminal.lean`. It uses five ordinary real representatives, and assumes separately for each torus coordinate that its two consecutive third differences are integers. These are the exact congruences inherited from a quadratic torus trajectory.

* `physicalHeight` proves that the fourth difference in height is nonnegative for the two-branch block with $e=3/52$, lower erosion $g(v)=(C-Bv)_+/2$, and angular radii at most $\min((C-Bu)/2,1/16)$. It works for all real $B,C$, including $B=\sqrt{22}/48$, $C=(2B+1/6)/3$.
* `physicalAngle` uses the actual folded angle $4t-1/2-\mathbf 1_{t\ge1/4}$ in the upper chart. It proves nonpositivity of the fourth difference after trimming each physical endpoint by $m$. It allows negative $R=\min(L,(1/4-5L)/3)$ and assumes the two weighted height-variation bounds displayed in the theorem. Here $m$ denotes the physical margin, e.g. the reciprocal of the number of coordinate pairs.
* `binaryMiddle` handles all 32 words at once. In these congruences the two simplified branch expressions are in $[-2,2]$ and the integer third differences are in $[-1,1]$. The equations therefore hold as equalities after sign reversal. Subtraction gives $2\tau_2-\tau_0-\tau_4=b_1-b_0$. If the folded fourth difference were positive, the middle branch would be 1. Applying the trimmed four-point inequality in forward or reverse order gives a contradiction.
* `flatAfterFourth` proves that two equal integer third differences vanish for five values in one open interval of width at most $1/2$. Their sum is an even integer of magnitude at most $3/2$. `secondFlat` covers the separate linear-input argument for a triple with an integer second difference in the same interval width.

With $K=|B|/(2e)=26|B|/3$, the forward and reverse variation budgets in `physicalAngle` are $K(d_0+3d_1+d_3)$ and $K(d_4+3d_3+d_1)$, where $d_i=|s_i-s_2|$. Either is bounded by $5K$ times the diameter of the five heights. If closeness is measured only to $s_0$, a common bound is ten times that distance bound times $K$. Choosing the shell bin constant smaller covers either convention.

The area integration, concentration, Euclidean ball estimate and optimization of the dyadic coefficient are separate mathematical steps. The kernel file concerns the deterministic local signs, flatness and their application to the actual profile.

Run `lake env lean -j1 -DwarningAsError=true OptimalTerminal.lean` with the event-pinned Lean 4.33.1 and Mathlib.
