# Counting the optimum-type configurations in the first two strips

Use sites [0,N), let p<k be the largest prime at most k, write g=k−p and N=p(k−1)+s. The small-strip rigidity theorem says that for (g+s)g log(k)/√k sufficiently small in the asymptotic range, an optimum hitting set has a principal column modulo p whose internal points are all present. Direct counting then gives Tₖ(N)=k+s−3. This note classifies the resulting equality case. The purely combinatorial counts below hold among the stated column-type configurations for all k,p,s in their ranges.

The principal column must have residue r<s. Otherwise its length is k−1, and its left and right external margins have lengths r and p+s−1−r. One margin has length at least p/2. The endpoint adjacent to that margin is forced by exactly the prime-step argument which forced internal points, since g times each chosen prime of size at most p/(3g) fits on the shorter side, and the longer side fits the other p−1 steps. Equality in the basic count would require both endpoints absent, giving a contradiction. Thus the principal column has length k, both endpoints are absent, and its remaining k−2 sites are selected. Each of the other s−1 mandatory columns supplies exactly one site. All other columns are empty. For large k the principal column is unique by its multiplicity.

Any progression with d<p meets this principal residue because its first p terms visit all residues modulo p. If it misses the principal interior it contains one endpoint and cannot contain both, since (k−1)d<(k−1)p. If it contains the left endpoint r at index j<g, the progression returns to the column at index j+p and selects the internal point r+pd. Thus any missed progression through this endpoint has j≥g, and hence d≤floor(r/g). The reflected right endpoint gives d≤floor((s−1−r)/g). Step p already hits the s mandatory columns. In the range 1≤s≤p all admissible steps are at most p for composite k>p.

For 1≤s≤g, no progression of smaller step requires attention, and the exact count is **s k^(s−1)**. For g<s≤min(2g,p), put h=s−g and

    F=(k−2)^g (k−1)^(h−1),     I=(k−2)^(g+1) (k−1)^(h−2).

The exact count is

    s k^(s−1) − h(h+1) F + h(h−1) I.

When h=1 interpret the last summand as zero. Here only ordinary intervals of k consecutive sites need checking. A left-side obstruction exists for r≥g. Its t=r−g+1 candidate intervals begin at a=0,…,t−1. The event of missing the interval starting at a forbids choosing the first point of any off-column u≥a and the second point of any off-column u≤a+g−1. The middle band has exactly g columns, excluding the principal r, so each failure event has size F. Two consecutive failure events intersect in I assignments by enlarging that band by one column.

For any fixed assignment, the starts a at which it fails form an interval: every selected first-row point covers an initial segment of starts and every selected second-row point covers a final segment. Thus the size of the union of failure events is tF−(t−1)I. Right-side obstructions are the reflections with r replaced by s−1−r. A principal column cannot have obstructions at both endpoints since s≤2g. Each side realizes t=1,…,h, proving the formula after summation.

Run `python3 check.py` for an independent check that enumerates the whole family of column-type choices in small examples and checks all actual arithmetic progressions. Its checks do not require an asymptotic threshold or make any optimality claim at those small lengths.
