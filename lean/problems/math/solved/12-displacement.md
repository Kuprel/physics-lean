# 12. Finite-mode displacement with an unbounded Hamiltonian

`static-source-interaction`

For a finite mode set $I$ use the Hilbert space
$\mathcal F=\ell^2(\mathbb N^I)$. Write $e_j$ for the unit occupation
in mode $j$. The free energy is the self-adjoint multiplier
$L(n)=\sum_j E_j n_j$, where every $E_j>0$. Its domain consists of
exactly the vectors $x$ with $\sum_n L(n)^2 |x_n|^2<\infty$.

## Coherent tests and Weyl unitaries

For $z\in\mathbb C^I$ the exponential vector has coordinates
$e(z)_n=\prod_j z_j^{n_j}/\sqrt{n_j!}$. Multiplying the absolutely
convergent one-variable exponential series gives
$\langle e(z),e(w)\rangle=\exp\langle z,w\rangle$.

These vectors are total. If a scalar generating function vanishes
everywhere, fix one variable and send its scale $t$ down to zero.
After removing the constant term, divide by $t$ and repeat. At each
step the series of absolute values at $t=1$ dominates the tail for
$0<t\le 1$. This isolates any given power, even if infinitely many
occupations contribute to its coefficient. Repeating for all variables
isolates each coordinate.

Define $W(a)$ on exponential vectors by

$$
W(a)e(z)=e^{-\|a\|^2/2-\langle a,z\rangle}e(a+z).
$$

The Gram matrices agree, so this prescription extends isometrically.
The inverse is $W(-a)$, as can be checked on the total set. Lean also
verifies the Weyl product law.

## Why the domain is preserved

The maximal lowering graph is $y_n=\sqrt{n_j+1}\,x_{n+e_j}$.
The raising graph is $y_{n+e_j}=\sqrt{n_j+1}\,x_n$ with zero entries
where $n_j=0$. Reindexing proves the adjoint identity, and testing
against individual basis vectors recovers the entire lowering graph.
The coefficient-uniqueness argument gives an equivalent raising test,

$$
y=a_j^\dagger x\quad\Longleftrightarrow\quad
\langle e(z),y\rangle=\overline{z_j}\langle e(z),x\rangle
\quad\text{for all }z .
$$

For a displacement vector $\beta$, move $W(\beta)$ across the pairing
and apply the adjoint test. This gives both identities

$
a_j^\dagger W(\beta)x=W(\beta)(a_j^\dagger+\overline{\beta_j})x,
\qquad
a_j W(\beta)x=W(\beta)(a_j+\beta_j)x .
$

Each $E_j n_j\le L(n)$. Thus on the full free domain all lowering,
raising and number vectors exist. Conversely, existence of all number
vectors gives $Lx\in\ell^2$ by a finite sum. Applying the two shift
identities to the ladders and their composite preserves this common
domain. Applying the inverse displacement gives equality of domains.

## Completing the square

Take $\alpha_j=-f_j/E_j$ and $C=\sum_j |f_j|^2/E_j$. For

$$
H=\sum_j\big(E_j a_j^\dagger a_j+f_j a_j^\dagger+
                     \overline{f_j}a_j\big)
$$

the coefficients of both linear terms in $W(\alpha)^{-1}HW(\alpha)$
vanish. The constant in each mode is $-|f_j|^2/E_j$. The resulting
identity $HW(\alpha)x=W(\alpha)(H_0-C)x$ holds on the entire domain.
Equivalently $(x,y)$ belongs to the graph of $H$ precisely when

$$
(W(-\alpha)y)_n=(L(n)-C)(W(-\alpha)x)_n\quad\text{for every }n .
$$

The forward implication follows by substitution. The reverse follows
because adding $CW(-\alpha)x$ gives a square-summable free-energy
vector. Testing the adjoint on each displaced basis vector gives the
same graph, proving self-adjointness.

The expectation is bounded below by $-C\|x\|^2$ since the free
contribution is a sum of nonnegative squared ladder norms.
Only $n=0$ has $L(n)=0$, so the eigenspace at $-C$ is spanned by
$|\alpha\rangle=W(\alpha)|0\rangle$. This normalized vector obeys
$a_j|\alpha\rangle=\alpha_j|\alpha\rangle$ and
$\langle 0|\alpha\rangle=\exp(-\|\alpha\|^2/2)$.

Lean proofs cover the [exponential series](../../../math/BosonSeries.lean),
[totality](../../../math/BosonTotal.lean), [occupation ladders](../../../math/BosonLadder.lean),
[graph tests](../../../math/BosonGraphs.lean), [Weyl law](../../../math/BosonDisplacement.lean),
[domain](../../../math/BosonDomain.lean), [Hamiltonian and conjugation](../../../math/BosonSource.lean)
and [ground state](../../../math/BosonGround.lean).
