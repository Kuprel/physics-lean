# The solution set is independent of the finite counterterm sum

Fix a four-dimensional metric and its inverse. For
$c=\sum_{j=0}^{n} b_j(K)$ the [matter calculation](../../../math/VacuumSource.lean)
gives $\Delta L=c$ and $\Delta T=cg$. Every spacetime derivative of $c$
vanishes. The inverse metric contracts $cg$ to $4c$, so its contribution
to $T-\frac14 g\,\mathrm{tr}_gT$ vanishes identically, even away from the
matter equations.

[`solution_sets`](../../../math/VacuumShifts.lean) uses the full field tuple
$(g,g^{-1},\phi,\rho)$ as the variable of a set. At every finite $K,n$
the two sets at levels $a+c$ and $a$ are equal. In particular neither
branch of the equivalence presupposes the pulse ansatz.
`observable_range` proves equality of the sets of possible readings of
any function of these fields for any two such regulators. The functions
$b_j$ need no regularity or bounds.
