# 8. Exact circuits and one fixed finite gate set

`universal-two-qubit-interactions`

Consider $m\ge 1$ qubits. Set $R_P(t)=\exp(itP)$ for
$P\in\{I,X,Y,Z\}$. On the computational basis, the controlled flip
$C_{ij}$ adds bit $i$ to bit $j$ modulo two. It is a self-inverse
unitary and $C_{ij}Z_j C_{ij}=Z_i Z_j$. Consequently
$$
\exp(it Z_i Z_j)=C_{ij}R_{Z_j}(t) C_{ij}.
$$
This obtains a two-wire interaction exactly. For anticommuting Pauli
strings $Q,R$ with $QR=iS$, conjugating $R$ by $\exp(i\pi Q/4)$
gives $iQR=-S$. Conjugate the rotation of $R$ at angle $-t$ to rotate
$S$ at $t$. Since $YZ=iX$ and $ZX=iY$, rotations of either wire give
every two-site Pauli rotation.

## From these steps to every unitary

Every string on three or more sites can be obtained from a two-site
string and a shorter one by the same conjugation. Choose two active
sites $j,k$. Put the original letter at $j$ in the first string only,
and split the letter at $k$ as a product of two Pauli letters up to
$i$. Put the other letters in the second string. The product now has
the required form $QR=iS$. This proves generation of all nonidentity
string rotations by induction.

Here is the local argument behind [exact generation](../../../math/GroupFromGenerators.lean).
The ordered product of the exponentials in the Pauli directions,
including $I$, has derivative at zero equal to the Pauli basis map,
which is invertible. The inverse function theorem thus supplies unique
small coordinates near identity. For a unitary, taking the inverse
adjoint preserves the order and conjugates the coordinates, so uniqueness
makes them real. All directions except $I$ have trace zero. Determinant
one therefore forces the small identity coordinate to be zero. Thus
the generated subgroup contains a neighborhood of identity in $SU(2^m)$.
Every special unitary has a traceless anti-Hermitian logarithm by adjusting
one eigenangle by a multiple of $2\pi$. Dividing the logarithm by a large
integer places its exponential in that neighborhood, and a finite power
gives the desired unitary.

A general unitary differs by a scalar of modulus one. The one-wire gate
$R_I(\arg z)=z I$ supplies exactly that scalar on the register. In the
degenerate case of zero wires every unitary is a scalar and the only
available circuit is the empty product, which suffices up to phase.

## Approximation

Fix the following alphabet for all tolerances.

* On any wire allow $R_P(1)$ and $R_P(-1)$ for $P=I,X,Y,Z$.
* On any ordered pair of distinct wires allow the controlled flip.

For each $P$, the steps add their angles and have period $2\pi$. Hence
the words contain $R_P(t)$ for all $t\in\mathbb Z+2\pi\mathbb Z$.
This subgroup is dense in $\mathbb R$ since $2\pi$ is irrational.
By continuity the closure of the words contains every required rotation.
The closure is closed under multiplication, so it contains all unitaries
by the exact argument.

For every $\varepsilon>0$ there is a finite word $W$ with
$\|U-W\|_{\mathrm{op}}<\varepsilon$. Consequently
$\|Ux-Wx\|_2<\varepsilon$ simultaneously for every $\|x\|_2\le 1$.
The open balls of radius $\varepsilon$ about the words cover the compact
unitary group. A finite subcover gives a common bound on word length
for each $m,\varepsilon$, without specifying a rate.

Lean checks the [wire actions](../../../math/RegisterWires.lean),
[interaction construction](../../../math/RegisterInteractions.lean)
and [exact and approximate circuits](../../../math/RegisterSynthesis.lean).
