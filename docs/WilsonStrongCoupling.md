# Confinement and a mass gap at strong lattice coupling

This page is about Wilson's lattice gauge theory in four dimensions at
fixed lattice spacing and small \(\beta\). Two facts are proved in Lean
for SU(n) with \(n\ge2\) and \(0\le\beta\le 1/1152\):

- the infinite lattice theory has a unique vacuum and a mass gap;
- rectangular Wilson loops obey an area law.

**This does not prove U18.** U18 concerns the continuum theory. There the
lattice spacing goes to zero and \(\beta\to\infty\), the opposite end from
the range covered here. Nothing below says that the gap or the area law
survives as \(\beta\) grows.

The results themselves are classical (Osterwalder and Seiler for the
strong-coupling gap and area law, Durhuus and Fröhlich for the slab
argument). What is new here is a complete formal proof for the actual
Wilson measure, with explicit constants.

## Convention

The weight of a configuration is \(\exp(-\beta\sum_p(1-\chi(U_p)))\) relative
to product Haar measure. Here \(\chi\) is the real trace divided by the
matrix size. For SU(n) this \(\beta\) is the usual \(2n/g^2\).

The general theorems hold for any compact, second countable, Hausdorff gauge
group with a continuous finite-dimensional unitary representation.

## The infinite lattice

[`WilsonInfinite`](../lean/math/WilsonInfinite.lean) takes the periodic
lattice with side \(L\) and lets \(L\to\infty\). For
\(0\le\beta\le1/1152\):

- the mean of every continuous observable converges (`state_tendsto`);
- the limit is the only probability measure on configurations of
  \(\mathbb Z^4\) that satisfies the single-link conditional equations of the
  Wilson weight (`state_gibbs`, `gibbs_unique`);
- it is translation invariant (`shift_state`);
- two local observables separated by \(n\) time steps have connected
  correlation at most \(C\,2^{-n}\), where \(C\) depends on the observables
  (`cluster`).

The conditional equations are stated in integrated form: averaging any
continuous observable over one link with its local weight does not change its
mean.

## The mass gap

The periodic law with even side is reflection positive at every real
\(\beta\) ([`WilsonMirror`](../lean/math/WilsonMirror.lean)). In the range
above this passes to the infinite lattice. Take the continuous observables of
finitely many links at times \(t\ge0\), with inner product

\[
 \langle F,E\rangle=\int \overline{F(\theta x)}\,E(x)\,dP(x),
\]

where \(\theta\) reverses time. Completing gives a Hilbert space, and moving
one time step gives an operator \(T\).
[`WilsonVacuum.mass_gap`](../lean/math/WilsonVacuum.lean) proves:

- \(T\) is self-adjoint and \(\|T\|\le1\);
- the constant observable is a unit vector \(\Omega\) with \(T\Omega=\Omega\);
- \(\|T\psi\|\le\frac12\|\psi\|\) whenever \(\psi\perp\Omega\);
- the spectrum of \(T\) lies in \(\{1\}\) and the disc of radius \(1/2\);
- if the gauge group is not trivial, some nonzero \(\psi\) is orthogonal to
  \(\Omega\).

So the mass gap is at least \(\log 2\) in units of the inverse spacing.

The constant \(C\) above depends on the observable, but the bound on \(T\)
does not. That step is general and is proved in
[`ReflectionGap`](../lean/math/ReflectionGap.lean): if
\(f(n)^2\le a f(2n)\) and \(f\) is bounded, then \(f(n)\le a\). Apply it to
\(4^n\|T^n\psi\|^2\) with \(a=\|\psi\|^2\), first for observables and then for
all \(\psi\perp\Omega\) by continuity.

Not proved: that \(T\) is positive, and that \(T\ne0\) on the complement of
the vacuum when \(\beta>0\), which would say that the gap is finite.

## The area law

For a rectangle with sides \(r\) and \(T\) in any coordinate plane of
\(\mathbb Z^4\),

\[
 |W(r,T)|\le 8n^3\,(32\,n^2\,2^{-r})^T .
\]

This is `special_area_law` in
[`WilsonStrongCoupling`](../lean/math/WilsonStrongCoupling.lean). The decay
rate per unit area is \(\log 2\). The factor \((32n^2)^T\) grows with the side
\(T\) only, so the bound is useful once \(2^r>32n^2\). For SU(3) that means
\(r\ge9\).

The proof cuts the lattice into slabs orthogonal to the direction of \(T\).

1. Freeze every link that does not point in that direction. Links pointing in
   that direction in different slabs are then independent, at any real
   \(\beta\). The loop is bounded by a product of \(T\) correlations, each of
   two links at distance \(r\) in one slab
   ([`loop_reduction`](../lean/math/WilsonAreaLaw.lean)).
2. The centre of SU(n) contains \(e^{2\pi i/n}\). Multiplying all links of one
   slab by it preserves the weight, so the mean of a single link is zero.
3. For \(\beta\le1/1152\) the frozen slab has exponential clustering with a
   constant independent of the frozen links, which bounds each correlation by
   \(8\cdot2^{-r}\).

On a periodic lattice the same bound holds for \(2r\le L\) and \(T\le L\), with
no dependence on \(L\). The earlier `WilsonLinks.area_law` was a
\(\beta\to0\) statement with a constant that depended on the box.

Step 1 has no restriction on \(\beta\). An area law at larger \(\beta\) would
follow from decay of the two-link correlation in one slab, uniformly in the
frozen links. That uniformity is a strong requirement and is not proved.

## Checks

[`CheckWilsonStrongCoupling`](../lean/checks/CheckWilsonStrongCoupling.lean)
spells out the definitions and lists the axioms of 28 theorems. All use only
`propext`, `Classical.choice` and `Quot.sound`.
