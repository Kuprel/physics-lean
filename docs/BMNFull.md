# Does the order of limits matter on the particle side?

**Yes for the two-loop Hamiltonian.** In the [earlier comparison](BMN.md)
we expanded in the effective coupling $g=\lambda/J^2$ at fixed charge $J$,
then increased $J$. Here we diagonalize the same two-loop polynomial on
the entire cyclic two-impurity space at fixed $g>0$ and increase $J$ first.
At mode $n=1$ and $g=1$ the coefficient of $1/J$ in the two-term expansion
is $-2$. For actual eigenvalues of that polynomial the coefficient is
$-3/2$. Both [values are checked](../lean/checks/CheckBMNFull.lean).

Keep $n\ge1$ fixed. We write $e$ for the energy shift above the free
pair and $a_n=gn^2-g^2n^4/4$. Suppose $a_m\ne a_n$ at every other
nonnegative integer mode $m$. Equivalently, avoid $g(m^2+n^2)=4$ for
$m\ne n$. The [existence theorem](../lean/math/BMNFullExistence.lean)
produces actual levels at all sufficiently large charges. Every choice
with $e_J\to a_n$ [satisfies](../lean/math/BMNFullLimit.lean)

$$
J(e_J-a_n)\longrightarrow -2gn^2+\tfrac12 g^2n^4.
$$

| Order of calculation | Coefficient of $g/J$ | Coefficient of $g^2/J$ |
|---|---|---|
| Extract the weak expansion at fixed $J$, then take $J$ large | $-2n^2$ | $0$ |
| Take $J$ large at fixed nonresonant $g$, then expand | $-2n^2$ | $n^4/2$ |

The [comparison of the limits](../lean/math/BMNFullOrders.lean)
includes a sequence $g_k=8/(2k+1)\to0$ avoiding all resonances.
No analyticity assumption about a limiting spectrum is needed.

## Where the extra term comes from

Set $\theta_m=m\pi/(J+1)$ for $0\le m\le\lfloor J/2\rfloor$ and write

$$
K_m=g(J/\pi)^2\sin^2\theta_m,\qquad
B_m=K_m-K_m^2/4,\qquad U_m=K_m\cos\theta_m.
$$

The [cosine basis](../lean/math/BMNFullBasis.lean) spans the entire
reflection-even gap space. The [cyclic word problem](../lean/math/BMNFullChain.lean)
is equivalent to a diagonal matrix with entries $B_m$ and a contact
interaction $-UU^T/(J+1)$. Eliminating the other modes yields the
[scalar equation](../lean/math/BMNFullRoot.lean)

$$
(e-B_n)(1-R_J(e))+\frac{U_n^2}{J+1}=0,\qquad
R_J(e)=\frac1{J+1}\sum_{m\ne n}\frac{U_m^2}{B_m-e}.
$$

Near the selected level all the other denominators are eventually
nonzero. For each fixed $m\ne n$ the weighted contribution vanishes.
At high $m$, however, the summand before division by $J+1$ approaches
$-4\cos^2\theta_m$ with
[error at most](../lean/math/BMNFullTail.lean) $64\pi^2/(gm^2)$.
The [exact sum](../lean/math/BMNFullDensity.lean) of $4\cos^2\theta_m$
over the whole band is $J+3$ for $J\ge2$. Consequently
[$R_J(e_J)\to-1$](../lean/math/BMNFullFeedback.lean). This halves the
contact contribution to the first correction. Discarding the high modes
before taking the limit would miss the effect.

## Could the projected string cutoff account for this?

For $0<gn^2\le4$ and the same isolation assumption,
[no growing sharp cutoff](../lean/math/BMNFullObstruction.lean)
in the [projected bosonic pair model](BMNCutoff.md) can give that
coefficient. Each energy is measured relative to its own limiting value.
The [excluded interval](../lean/math/BMNCutoffExcluded.lean) applies
even to cutoff schedules with no limiting ratio $L^2/J$.

The two-loop polynomial is being used outside a uniform weak-coupling
regime. At fixed $g$ the highest $K_m$ grow without bound and $B_m$
becomes negative. The projected string Hamiltonian also omits other
states and higher interactions. This calculation shows why matching two
weak coefficients does not justify exchanging the limits. It leaves
the physical [AdS/CFT question](U23Roadmap.md) open.
