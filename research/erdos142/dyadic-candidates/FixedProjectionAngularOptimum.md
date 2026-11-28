# Exact angular capacity at one upper height

Fix angular centers $c_0=1/8,c_1=3/8$. On branch $\tau$ write $t=c_\tau+\delta$ and lift to $y=4\delta$, so that the common torus projection is $t\mapsto 4t$. Each branch can have its own open interval of real displacements, with arbitrary endpoints. Suppose all displacements lie in a common interval of length at most $w\le1/4$. The two physical arcs have disjoint interiors. The one-arc case is allowed. Require every five-term torus quadratic in the angular block to have $\Delta^4y\le0$, and require equality to give an ordinary real quadratic.

The largest possible total arc length is
$$
H(w)=
\begin{cases}
2w,&0\le w\le1/16,\\
2w/3+1/12,&1/16\le w\le1/5,\\
(5+w)/24,&1/5\le w\le5/23,\\
w,&5/23\le w\le1/4.
\end{cases}
$$
The upper bounds hold even if only the fourth-difference sign is required. This is a local statement for one physical interval per branch and these two designated lifts.

## Upper bound

Translate both displacement intervals together and write them as $I_0=(0,p), I_1=(d,d+q)$. If both are nonempty, their actual displacement span is $w_0=\max(p,q,d+q,p-d)\le w$. The sign condition implies
$$ 3(p+q)-2w_0\le1/4,\qquad 23p+24q\le5. \tag{1}$$
The first bound admits a short proof. Suppose it fails. Then $p+3q>1/4$ because $w_0\ge p$. Consider the palindromic branch words $00100$ and $01110$ and choose $\delta_4=\delta_0$, $\delta_3=\delta_1$. The range of $\delta_0+3\delta_2-4\delta_1$ in these two words is respectively
$$ (3d-4p,\;p+3q+3d),\qquad (-d-4q,\;p+3q-d). $$
Both lower endpoints are below $1/4$: the first is at most $3w_0-3q-4p<w_0-p-1/4$, and the second is at most $w_0-p-4q$. At least one upper endpoint is at least $p+3q>1/4$. Hence one word realizes the value $1/4$. Its two third differences of $y$ are $(-1,1)$, and its physical angles give a torus quadratic, contradicting the sign.

The second inequality in (1) has a seven-node exact polyhedral proof, detailed below. It implies both $24(p+q)-w_0\le5$ and $p+q\le5/23$. Together with $p+q\le2w_0$ and the first inequality in (1) these give the stated bounds for two arcs. A single arc trivially has length at most $w$.

## Attainment

The following displacement intervals have total span $w$. A common translation by $-w/2$ confines them to $[-w/2,w/2]$, as in the height-budget construction.

|range|$p$|$q$|$d$|
|---|---:|---:|---:|
|$[0,1/16]$|$w$|$w$|$0$|
|$[1/16,1/5]$|$w$|$(1/4-w)/3$|$0$|
|$[1/5,5/23]$|$w$|$(5-23w)/24$|$(5w-1)/8$|
|$[5/23,1/4]$|$w$|absent|irrelevant|

The third segment moves both endpoints of the second arc. At $w=5/23$ that arc disappears. The one-arc construction is valid because all physical angles then lie in an interval of length at most $1/4$, so their two integer third differences have absolute value strictly less than one. For every other segment the verifier checks both the fourth-difference sign and the equality case.

## Exact finite proof

Let $D$ map a five-tuple to its two third differences, with columns $(-1,0),(3,-1),(-3,3),(1,-3),(0,1)$. Let $b=4D\delta$. A physical torus quadratic is equivalent to $b\in\mathbb Z^2$ and $b+D\tau\equiv0\pmod4$. Also $|b_j|<4$ because the total displacement span is at most $1/4$. For a fixed branch word, the possible $b$ form the open image of its five-dimensional box under $4D$. This is the interior of a two-dimensional sum of five line segments. Its sides are parallel to these segments, so its ten signed supporting directions are normals to the five columns. With positive $p,q$, strict satisfaction of all ten support inequalities is equivalent to membership in the open image.

For such a normal $n$, set $z_i=n\cdot D_i$. The upper support is exactly
$$ 4\left(p\sum_{\tau_i=0}(z_i)_+
         +q\sum_{\tau_i=1}(z_i)_+
         +d\sum_{\tau_i=1}z_i\right).$$
To exclude $b$ it suffices and is necessary that at least one support be at most $n\cdot b$. Each forbidden pair and word therefore gives a disjunction of at most ten closed linear halfspaces in $(p,q,d)$. Across the 32 words there are only twenty distinct clauses for $b_1>b_0$; including $b_1=b_0\ne0$ gives twenty-four.

Only four particular obstructions are needed for the upper bounds: $(01110,(-1,1))$, $(00100,(-1,1))$, $(00010,(-1,3))$ and $(00011,(-1,2))$. The Python verifier starts with the bounded polytope $p,q\ge0$, $p,q,d+q,p-d\le1/4$ and the closed violation of the requested inequality. At each node it finds a required clause not yet valid throughout that polytope, intersects successively with each possibly valid halfspace, and verifies every resulting child. Vertices are enumerated by three-plane intersections with integer homogeneous coordinates. A node whose vertices all lie on a required violation boundary has no strict violation. The first inequality of (1) closes in four nodes, and the second in seven. No numerical solver or generated list of branching choices is needed.

For the lower bound the endpoint triples $(p,q,d)$ of the first three segments are $(0,0,0),(1/16,1/16,0),(1/5,1/60,0),(5/23,0,1/92)$. In each of the twenty-four clauses the verifier finds one halfspace holding at both ends of each segment. By affinity it holds throughout. Thus $\Delta^4y\le0$ and equality forces both third differences to vanish. For a linear input this ordinary quadratic has integral second difference $k$, with $4k=y_0+y_4-2y_2$ of magnitude at most $2$. In fact the bound is strict by the open intervals, so $k=0$.

Run the independent standard-library replay:

    python3 check_general_angular_upper.py
