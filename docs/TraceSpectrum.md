# Finite-rank spectra, bosonic towers and the character

Consider the two [oscillator Hilbert spaces](OscillatorDictionary.md)
at a positive rank \(N\). Their Hamiltonians count matrix degree and
particle degree above the filled sea, respectively. The following
results concern the full Hilbert spaces of this model.

## Energy levels

Let \(c_N(p)\) count occupation lists \(a_2,\ldots,a_N\) of nonnegative
integers with \(\sum k a_k=p\). Both eigenspaces of energy \(p\) have
dimension \(c_N(p)\).

* [Centered generators](../lean/math/CenteredGenerators.lean) together with the
  removed first trace generate the symmetric polynomial ring. A
  surjective endomorphism of a Noetherian ring is injective, by
  stabilization of the kernels of its powers. This proves
  [algebraic independence](../lean/math/IndependentTraces.lean) after omitting
  the first generator.
* [Trace products](../lean/math/TraceOccupation.lean) form an independent total
  family. Vectors of different energies are orthogonal. Subtraction of
  the finite-dimensional projection at energy \(p\) leaves an eigenvector
  orthogonal to the entire family, which must vanish. This excludes
  extra eigenvectors in the completion. [EnergyMultiplicities](../lean/math/EnergyMultiplicities.lean)
  relates eigenvectors of the time group to its full strong generator.
  [TraceSpectrum](../lean/math/TraceSpectrum.lean) gives the dimension formulas.

## The free comparison

Take the independent Hilbert space of square-summable amplitudes on
occupation lists, with time phase \(e^{-ipt}\). If the labels range from
2 through \(N\), the [unitary](../lean/math/TruncatedTower.lean) maps the empty
configuration to the matrix vacuum and each elementary excitation to
the [normalized projected trace](SingleTrace.md). A choice of basis
remains inside degenerate levels. [TowerDictionary](../lean/math/TowerDictionary.lean)
matches every ordered transition between the vacuum and these singles,
including the corresponding matrix units between singles. Its normalized
functionals agree for all smooth compact time sources driving those
transitions. The transition operators vanish on the orthogonal complement
of this finite subspace. The time comparison holds on every state.

With one boson of **every** integer energy from 2 upwards, the
[uncut tower](../lean/math/UncutTower.lean) agrees in multiplicity through
energy \(N\) and has exactly one extra state at \(N+1\). For every
complex linear isometry \(V\) from this tower into the matrix model
there exist a unit vector \(x\) of energy \(N+1\) and \(t\in[0,2\pi]\)
such that

\[
 \|V U_{\rm free}(t)x-U_N(t)Vx\|^2=2.
\]

Indeed the projection of \(V\) between the two levels has a
[nonzero kernel](../lean/math/TowerSeparation.lean). For a unit vector in that
kernel the modulated orbit has zero average real overlap with its
initial vector, giving the [finite-time test](../lean/math/PeriodicEnergyTest.lean).
The witness can depend on \(V\). There is no conclusion here about a
bulk theory including additional degrees of freedom or interactions.

## Signed corrections

Write \(C_N(q)=\sum_p c_N(p)q^p\) and let \(C_\infty\) count the uncut
tower. Set \((q)_m=\prod_{j=1}^{m}(1-q^j)\). The [rank recurrence](../lean/math/TraceCounting.lean)
splits states according to whether the highest mode is occupied. It gives
the [product identity](../lean/math/RankCharacter.lean) and the
[giant-graviton expansion](../lean/math/GiantExpansion.lean)

\[
 C_N(q) = \frac{1-q}{(q)_N}
 = C_\infty(q) \sum_{m\ge0}
   \frac{(-1)^m q^{mN+m(m+1)/2}}{(q)_m}.
\]

These are formal power series over the integers. The sum converges
coefficient by coefficient. This agrees with the expansion of the
\(U(N)\) index in [equations (1.5) and (1.6)](https://arxiv.org/abs/2402.19452)
after multiplication on both sides by \(1-q\) to remove the degree-one
mode. The inner denominator \((q)_m\) retains its first factor.

The [telescoping identity](../lean/math/GiantSeries.lean) gives a sharp error
formula. If terms through \(m\) are kept, the first difference between
the approximation and \(C_N\) is \((-1)^m\) at degree
\((m+1)N+(m+1)(m+2)/2\). For example, at \(N=4\) keeping the first
correction works through degree ten and undercounts degree eleven
by one. See the [checks](../lean/checks/CheckTraceSpectrum.lean).

The signed terms have been derived here from state counting. A
worldvolume theory of wrapped D3-branes would be additional input.
[U23](../todo.txt) asks for an independent construction of the
interacting bulk and boundary theories.
