# When can the Kitaev chain recover supersymmetry?

U6 asks for lower and upper bounds strictly inside $(0,1/2)$.
[The Lean proof](../lean/physics/KitaevStrict.lean#L24-L45) gives
**$0.457 < a_* < 1/2-\varepsilon$** with $\varepsilon=10^{-6}$.
Here $a_*$ is the first coupling in $[0,1/2]$ at which the limiting ground
energy per site $e(\alpha)$ of the [periodic ring](../lean/math/KitaevBound.lean#L31-L54)
vanishes. The proof also gives $e(\alpha)=0$ throughout $[1/2-\varepsilon,1/2]$.

The [lower bound](../lean/physics/Kitaev457.lean#L48-L75) includes the endpoint.
For every real $0\le\alpha\le457/1000$, the limit exists and is strictly
positive. The [upper bound](../lean/physics/KitaevRestoration.lean#L527-L544)
uses a finite-ring estimate on the total energy. For $N\ge 2^{30}$ and
$1/2-\varepsilon\le\alpha\le 1/2$, it lies between zero and $2^{-49}/N^2$.
The estimate extends far enough to give a zero strictly below $1/2-\varepsilon$.
The local proof adapts the [standalone upper-bound argument](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper)
to the same Hamiltonian and ground energy definition as the lower bound.

A [stronger conjecture](../lean/math/KitaevBound.lean#L56-L62)
puts $a_*$ in $(0.46,0.47)$ with $e(\alpha)=0$ for every
$\alpha\in[a_*,1/2]$. This single-transition claim remains open. The numerical estimate near 0.463 in
[Miura and Totsuka, Fig. 3](https://arxiv.org/pdf/2410.13354#page=4)
motivates the question. The proof uses no simulation or experimental input.

## Checking the proof

From the `lean` directory with the project's dependencies installed, run

```sh
lake build physics.KitaevStrict
lake env lean checks/CheckKitaev.lean
```

The first command checks the entire argument, including the integer
certificates. The [second command](../lean/checks/CheckKitaev.lean) tests the
endpoint for an arbitrary sequence of ground energies and audits every
declaration in the imported mathematical modules. The only logical
axioms used are `propext`, `Classical.choice` and `Quot.sound`. Both commands
work without Python or an optimization solver.

## Model and meaning

At each site take Hermitian Majorana generators $b_j,c_j$ squaring to
the identity. Distinct generators anticommute. For $0\le\alpha\le1/2$
use periodic indexing, with $b_L=b_0$, and set

$$
Q_L=\sum_{j=0}^{L-1}\big((1-\alpha)b_j+i\alpha b_jb_{j+1}c_j\big),
\qquad H_L=\tfrac12 Q_L^2,\qquad
e(\alpha)=\lim_{L\to\infty}\frac{\lambda_{\min}(H_L)}{L}.
$$

The supersymmetry of the equations is built into the model.
The question is whether the ground state preserves it. Following
[Miura, Shimomura and Totsuka](https://arxiv.org/abs/2310.19493),
we use positive limiting ground energy per site as the criterion for
spontaneously broken supersymmetry. A vanishing limit allows positive
total ground energies at finite sizes.

## Existence and the finite-size error

The [limit proof](../lean/math/KitaevLimit.lean) uses a uniform finite-size bound.
Let $E_L$ be the minimum energy of the periodic chain with $L\ge3$ sites.
Define $F_L$ by **omitting the entire last summand of the charge** before
squaring and dividing by two. In particular this convention omits the last
linear term as well as the cubic term crossing the boundary.

Each charge summand is odd and has operator norm at most one. When one
is added or removed, its anticommutator with the sum of open-chain terms
has norm at most eight. Disjoint odd words anticommute. Each of the two
sites can meet at most two directed nearest-neighbor terms, and each
anticommutator costs at most two in operator norm. The square of the changed
term costs at most one more. The factor of $1/2$ in the Hamiltonian gives
a bound of $9/2$ on the change in the minimum energy.

Splitting a chain into adjacent pieces leaves the charge
$Q_m\otimes I + Z^{\otimes m}\otimes Q_n$. The left parity operator
anticommutes with $Q_m$. Squaring therefore makes the minimum energies
add exactly. Applying the one-term estimate at the cut and at the closing
bond gives

$$
|F_{m+n}-F_m-F_n|\le 9/2,\qquad |E_L-F_L|\le 9/2.
$$

Both $F_n+9/2$ and $9/2-F_n$ are subadditive. The former, divided by $n$,
has a limit by subadditivity and nonnegativity. Applying the subadditive
bound to both sequences gives

$$
|F_n-ne(\alpha)|\le 9/2,\qquad
|E_L/L-e(\alpha)|\le 9/L.
$$

The estimate is uniform in $\alpha$. The finite-ring minima depend
continuously on $\alpha$, so the limiting density is continuous. By
[KitaevBound](../lean/math/KitaevBound.lean) the density is positive for
$0\le\alpha<\pi/(\pi+4)$, and at $1/2$ every ring has a zero-energy
ground state. Consequently the nonempty compact zero set has a least
element. The theorem `target_iff` gives the remaining problem an equivalent
form using only finite minima. Positivity at a given coupling is equivalent
to $F_n>9/2$ for some $n$. Zero density requires $F_n\le9/2$ for every $n$.

## An exact local inequality

Use $f_j=i c_j$, so that the two real matrices at site $j$ carry
the Pauli factors $X$ and $iY$ and the usual preceding $Z$ string. On a
block of $n$ sites define

$$
R_\alpha=(1-\alpha)\sum_{j=0}^{n-1}b_j
        +\alpha\sum_{j=0}^{n-2}b_j b_{j+1}f_j .
$$

Here $R_\alpha$ includes **all** linear terms. It is the restriction of
the ring charge to terms supported in the block and differs from the
open charge used to define $F_n$.

Each certificate gives one fixed odd Hermitian operator $A$ on the
block, an even Hermitian operator $B_\alpha$ on its first $n-1$ sites,
and a positive integer $m$. Write $\tau$ for one-site translation.
Lean verifies the following inequality with $m=1$. The independent
[Python checker](../lean/checks/kitaev/check_kitaev.py) verifies the larger margins
in the table.

$$
\frac12\{R_\alpha,A\}+B_\alpha-\tau B_\alpha \succeq m I .
\tag{1}
$$

Both methods check the two endpoints of each interval, using the same $A$ and
$m$ at both ends. Interpolate $B_\alpha$ linearly. Both sides of (1)
are affine, so the inequalities cover every real coupling in between.

| Sites | Coupling interval | Certificate | Python margin $m$ |
|---:|:---:|:---|---:|
| 6 | $[0.439,0.455]$ | [Six-site coefficients](../lean/checks/kitaev/kitaev_45500.txt) | 24,725,088 |
| 7 | $[0.455,0.457]$ | [Seven-site coefficients](../lean/checks/kitaev/kitaev_45700.txt) | 65,199 |

Together with the analytic lower bound these intervals cover $[0,0.457]$,
since $\pi/(\pi+4)>0.439$ (already $\pi>3.14$ suffices).

## How Lean checks the matrices

The [six-site](../lean/physics/KitaevSix.lean) and [seven-site](../lean/physics/KitaevSeven.lean)
files supply integer matrices. At elaboration time a small expander turns
sparse rows into natural-number literals. Lean verifies the resulting
matrices directly, so neither the expander nor the coefficient search
needs a correctness assumption.

The [finite tests](../lean/physics/KitaevCheck.lean) check symmetry, the parity and
boundary identities for $A$, and the charge at each endpoint. The
[correctness proof](../lean/physics/KitaevVerify.lean) identifies the row and column
indices with the model's bit strings, site zero in the least significant
bit. It proves that the integer charge equals $100000R_\alpha$ and that
the two placements of $B_\alpha$ give the correction in (1). The Lean
argument needs only Hermiticity of $B_\alpha$ for this telescoping step.

Write $D=2^n\le128$, $s=2^{32}$ and

$$
P=200000\left(\tfrac12\{R_\alpha,A\}+B_\alpha-\tau B_\alpha-I\right).
$$

For each endpoint an integer matrix $G$ satisfies the entrywise test

$$
\left|\left(s(P-sI)-GG^\dagger\right)_{ij}\right| \le 2^{56}.
$$

The error matrix is Hermitian. Applying the eigenvector equation at a
coordinate of largest absolute value bounds its smallest eigenvalue below
by $-D\,2^{56}\ge -s^2$. Hence $sP\succeq GG^\dagger\succeq0$, which gives
(1) with $m=1$. Interpolation is also proved in Lean.

For speed, [KitaevPacking](../lean/physics/KitaevPacking.lean) adds $2^{51}$ to each
signed factor entry and packs the shifted entries in base $2^{112}$.
Reversing one row makes the middle digit of the product encode the dot
product. A digit is less than $2^{52}$ and
$128(2^{52})^2=2^{111}<2^{112}$. The proof rules out carries and removes
the offset. All ten finite tests use `decide +kernel`.

## From the local inequality to the limit in Lean

[KitaevBlock](../lean/math/KitaevBlock.lean) rewrites each interior cubic as
a string of $Z$ factors on the sites before $j$, the identity at $j$
and a bit flip at $j+1$. The tests on $A$ require anticommutation
with the full block parity, the first bit flip and the parity on all
sites except the last. These identities remove the external charge
terms and both boundary crossings from the anticommutator.

[KitaevWitness](../lean/math/KitaevWitness.lean) sums (1) over $N$ consecutive
positions on a line. Each translated $A$ carries a preceding parity
string. Write $S$ for the sum of those translates. The $B_\alpha$ terms
telescope to two ends with a norm bound $C$ independent of $N$.
Disjoint translates anticommute, so only overlapping blocks contribute
to $S^2$. Lean proves $S^2\preceq NrI$ with
$r=2(2n-1)\|A^2\|$. Adding one final site with identity on the right
matches the open charge $Q$ defining $F_{N+n}$. Thus
$\{Q,S\}\succeq2(N-C)I$.

Expanding $(Q-tS)^2\succeq0$ gives, for $t\ge0$,

$$
F_{N+n}\ge \tfrac12\left(2t(N-C)-t^2Nr\right).
$$

With $t=1/(r+1)$ the right-hand side eventually exceeds $9/2$.
The finite-size criterion then gives $e(\alpha)>0$.

## An independent quantitative bound for rings

The following direct ring argument gives an explicit positive lower
bound using the Python margins. The Lean theorem above proves strict
positivity without computing these particular rational bounds.

Consider any non-wrapping block of $n$ consecutive sites in a ring of
$L>n$ sites. Denote by $A_r$ the translate of $A$ starting at $r$.
All odd charge words wholly outside the block anticommute with each
odd word of $A_r$. Two more cubic words cross its edges.

* The incoming cubic shares only the first $b$ generator of the block
  with the algebra inside it. No word in $A$ contains that generator.
* The outgoing cubic uses both $b$ and $f$ on the last site. Each word
  of $A$ contains both or neither.

Indeed two odd Majorana words anticommute if they share an even number
of generators, by counting swaps of distinct generators. Thus both edge
terms drop out of the anticommutator. Consequently
$\{Q_L,A_r\}=\{R_{\alpha,r},A_r\}$, where $R_{\alpha,r}$ is the translated
block charge. All terms of (1) are even, so preceding Jordan–Wigner strings cancel in
the embedding and the matrix inequality is preserved.

Put $N=L-n+1$, $S=\sum_{r=0}^{N-1}A_r$, and let $M$ be the sum of
absolute values of the coefficients of $A$. Every word is unitary,
so $\|A_r\|\le M$. The translates of $B_\alpha-\tau B_\alpha$ telescope
to two boundary terms. In any unit ground vector of the ring,

$$
Nm-2\|B_\alpha\|
\le \tfrac12\langle Q_L S+S Q_L\rangle
\le \sqrt{2E_L}\,\|S\| .
$$

The last inequality is Cauchy–Schwarz and $Q_L^2=2H_L$. In $S^2$
the ordered pairs with disjoint blocks cancel in opposite orders.
For each starting position at most $2n-1$ positions overlap, so
$\|S\|^2=\|S^2\|\le N(2n-1)M^2$. For sufficiently large $L$ the left
side above is positive. Squaring, dividing by $2LN(2n-1)M^2$, and
passing to the limit gives

$$
e(\alpha)\ \ge\ \frac{m^2}{2(2n-1)M^2}\ >\ 0 .
$$

The argument uses no assumption of a translation-invariant ground
vector, a spectral gap, or monotonicity in the coupling.

## Replaying the integer certificates

From the `lean` directory run

```sh
python3 -B checks/kitaev/check_kitaev.py
```

The checker needs only the Python standard library. It uses integer
arithmetic and reports the final energy bound as a rational number.

Each file begins with the block length, lower and upper endpoints in
units of $10^{-5}$, a common coefficient scale, and $m$. The scale
records the rounding convention. Use the stored integers directly for
the coefficients and $m$. An `A` row contains a hexadecimal mask and
one coefficient. A `B` row contains a mask and the two endpoint
coefficients. Multiply the selected generators in increasing bit order
with bit $2j$ representing $b_j$ and bit $2j+1$ representing $f_j$.

The checker constructs matrices directly on bit strings with site zero
in the least significant bit. It checks the parities, boundary support
and symmetry, then subtracts $mI$ in (1) and multiplies by $200000$.
The matrix has even and odd parity blocks. The checker verifies that
the off-block entries vanish. Fraction-free elimination verifies that
all leading principal minors of both blocks are positive at each endpoint.
This proves positive definiteness by Sylvester's criterion, with no
eigenvalue tolerance.

Run `python3 -B checks/kitaev/make_lean.py --check` to compare both Lean
data files byte for byte with the output generated from the coefficients.
Omit `--check` to regenerate them. The [generator](../lean/checks/kitaev/make_lean.py)
uses integer square roots and rounded integer division to construct
triangular Gram factors. Rebuilding the Lean proof checks the residuals
of those factors exactly.

## Optional search

The [search program](../lean/checks/kitaev/search.py) uses semidefinite
optimization to find coefficients. For $A$ it enumerates symmetric odd
words subject to the two boundary rules, keeping one representative per
translation class at its leftmost allowed position. For $B$ it uses all
nonidentity symmetric even words on the first $n-1$ sites.

Fix the coefficient of $b_1$ to one. At the higher endpoint optimize the
margin in (1) over the remaining coefficients of $A$ and $B$. Then fix
$A$ and optimize $B$ at the lower endpoint. The program rounds the
coefficients, reduces the margin, and passes the resulting integers to
the independent checker before writing a file. A failed search says
nothing about whether some other certificate exists.

These commands use Python 3.12 with Clarabel 0.11.1, NumPy 2.5.5 and
SciPy 1.18.1. Use fresh output paths. Different numerical solvers can
produce different coefficients.

```sh
python3 -B checks/kitaev/search.py 6 43900 45500 /tmp/kitaev-six.txt
python3 -B checks/kitaev/search.py 7 45500 45700 /tmp/kitaev-seven.txt
```
