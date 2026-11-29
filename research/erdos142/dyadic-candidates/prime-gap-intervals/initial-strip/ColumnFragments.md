# Shape of thin columns and capacity of the neighbouring slopes

Use the notation of [DenseColumn.md](DenseColumn.md), with $h=|A|$, $t=h-p+1$, $l=|C|$ and row indices starting at zero. The conclusions below hold without any assumed dense column.

## A nearly contiguous fragment of every prime-length column

Take $k=p$ and let $T=\{j:c_0+pj\in A\}$ be its occupied rows in a fixed column, $M=|T|$. For every $1\le d<p$,
$$
 M-|T\cap(T+d)|\le d+h-l. \tag{1}
$$
Indeed the row residue fibres modulo $d$ are in bijection with the physical fibres modulo $d$. All $d$ fibres meet $C$ since $l\ge p-1$. Let $E$ count fibres which have no site in $T$. In a nonempty fibre the number of internal nonempty runs of missing rows equals the number of its occupied sites minus one minus the number of its consecutive occupied pairs. Across all fibres this is $I=M-(d-E)-|T\cap(T+d)|$. In the physical list each internal run of $v$ missing rows requires at least $v+1$ outside hits, because $v$ hits would force all $v+1$ jumps to equal their maximum $p$. Each end run of $v$ requires at least $v$, since the distance to the virtual endpoint is strictly larger than $vp$. An entirely missing fibre holding $v$ column sites requires at least $v-1$, by partition into ordinary $p$-blocks in its physical coordinate. Hence $h-M\ge(l-M)+I-E$. Substituting $I$ proves (1), including for large $d$ with short fibres.

If $1\le M<p$, summing (1) for $1\le d\le M$ shows that at most $M(h-l)$ unordered pairs of occupied rows have distance greater than $M$. The sum of $M-d$ in that range equals the total $M(M-1)/2$ unordered pairs. In particular $h\ge l$ whenever this estimate applies. Put $v=\lfloor\sqrt{M(h-l)}\rfloor+1$. Among $t_1<\cdots<t_M$ discard $v-1$ points at each end, with nothing asserted when $2v>M+1$. Then $t_{M-v+1}-t_v\le M$: if larger, all $v^2>M(h-l)$ cross pairs between the first and last $v$ rows would have distance greater than $M$. Thus an interval of at most $M+1$ rows contains at least $M-2\lfloor\sqrt{M(h-l)}\rfloor$ of the occupied rows. For $h-l=o(M)$ this column is a vertical segment up to $o(M)$ edits.

There is a finite connection to fixed progression length. If $A$ itself avoids $\ell$-term progressions for an integer $\ell\ge2$, each consecutive run of occupied rows in $T$ has size at most $\ell-1$. The number of runs is $M-|T\cap(T+1)|\le1+h-l$ by (1). Hence each column has at most $(\ell-1)(1+h-l)$ hits. This holds for actual hitting sets at every excess, without an asymptotic assumption.

## Every nearby integer slope other than the principal one

For fixed $g=k-p$ and an integer $e\ne p$ with $e/p\to1$, the points of $A$ on any one column modulo $e$ number
$$
 O(t+|e-p|+g+\sqrt p+1).
$$
In particular a counterexample at fixed gap with $h-p=O(p/\log p)$ can put only $O(p/\log p)$ points on every single line of integer step $e=p+O(p/\log p)$ other than $p$.

For $e<p$, every residue modulo $e$ contains a $k$-term progression, since $N\ge k(p-1)\ge ke$. Any one class therefore has at most $h-e+1$ points. For $e>k$, suppose its chosen column contains $M\ge1$ points whose span is $De$ in the physical coordinate. Between two consecutive such points at distance $j e$ there are at least $j$ outside hits, since $je-1\ge jk$ and all ordinary $k$-blocks require a hit. Their sum is $D$. The portions before the first and after the last contain at least $(N-De-1)/k-2$ disjoint ordinary $k$-blocks. Thus $h\ge M+D+(N-De-1)/k-2$ and $M\le t+O(1+|e-k|)$ because $D\le N/e\ll p$.

It remains to handle $p<e\le k$. Here $e$ is composite. Write $e=bd$ where $b$ is its smallest prime factor, so $2\le b\le\sqrt k$ and $d=e/b$. Each residue modulo $d$ has length $n_r$ in its own coordinate with $bk-O((g+1)b)\le n_r\le bk$. The number of required hits is at least $b-1$ since $(g+1)b=o(k)$ at fixed gap. In a minimal fibre with exactly $b-1$ hits at coordinates $y_1<\cdots<y_{b-1}$, the virtual-boundary maximum gap condition gives $n_r-(b-j)k\le y_j\le jk-1$. Thus all its selected physical sites belong to the union of $b-1$ bands around $jkd$, each of width $O(p(g+1))$. The complement of that union consists of at most $b$ intervals. Disjoint ordinary $k$-progressions in the complement give the union a total capacity $O(t+b(g+1))$, since $N/k\ge p-1$. Consequently there are $O(t/b+g+1)$ minimal fibres. Relative to the reference value of $b$ points per fibre, each such fibre has deficit one and no other fibre has a deficit. The total surplus is therefore $h-bd+O(t/b+g+1)=O(t+g+1)$. Every $d$-fibre, and thus every $e$-column it contains, has at most $b+O(t+g+1)$ sites. This proves the bound even when $e$ has a very small prime factor.
