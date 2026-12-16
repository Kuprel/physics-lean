# Does area loss bound the information a detector reads?

**No, if the sender can reset a local field mode and the area calculation counts the outgoing field alone.** The decoder can recover an equally likely bit with 75% accuracy while the area loss in entropy units is arbitrarily small. Lean checks the following statements in the first-order optical model of [NullSlab](FromAxioms/NullSlab.lean).

| Allowed preparation | Result |
| --- | --- |
| Deterministic local channels on the vacuum, including a reset | [A local counterexample](FromAxioms/ResetGlobal.lean) |
| Incoming finite-energy packets, detection confined to the slab | [A counterexample with two messages](FromAxioms/SheetSignal.lean) |
| Each signal obtained by a unital channel on the slab vacuum at each regulator | [The bound, including the decoding error](FromAxioms/SignalBudget.lean) |

## Local preparation and detection

The physical input is a free complex chiral fermion with the negative frequencies filled. A mode is local here when its smearing is supported on the closed slab. We use its occupation as the observable, the vacuum-subtracted point-split stress as the gravitational source, and a uniform transverse profile of unit area. For the vacuum two-point function see the [free Dirac field construction](https://ir.cwi.nl/pub/31292/31292.pdf) and [Resolving modular flow](https://arxiv.org/pdf/2008.07532).

**The vacuum.** On $L^2(\mathbb R,\mathbb C)$ take the [orthogonal projection](FromAxioms/ResetPlancherel.lean) $P=\mathcal F^{-1}1_{k<0}\mathcal F$. For any finite set of tests, split each test into its filled and empty parts. An orthonormal basis for each span gives a [matrix representation](FromAxioms/ResetFinite.lean) with one [two-level factor](FromAxioms/ResetBlocks.lean) per basis vector. Its normalized positive vacuum functional has exactly the two-point function $\langle u,Pv\rangle$ on the requested tests.

**One algebra for all tests.** Order the finite sets by inclusion. Consider [families of operators](FromAxioms/ResetFamily.lean) with a uniform bound on their action and that of their adjoints for sufficiently large sets. Identify families that agree on all supersets of some finite set. Each anticommutation relation then holds exactly since it only involves two modes. A [single ultrafilter](FromAxioms/ResetLimit.lean) containing all these tails gives a positive normalized expectation by taking limits of squared norms and using polarization. On every pair of tests the vacuum expectation is already constant once both tests are included. This gives [one complex algebra with adjoint and one vacuum](FromAxioms/ResetInfinite.lean) for the entire calculation.

**The bit.** Fix a normalized real mode $f$. To send zero or one, exchange its occupation with an empty or filled auxiliary mode and discard the auxiliary output. The [unitary gate](FromAxioms/ResetSwap.lean) and its [two-point action](FromAxioms/ResetCAR.lean) follow from the canonical anticommutation relations. The [two output states](FromAxioms/ResetOutput.lean) are normalized and positive. With $p=|f⟩⟨f|$ their covariances are $Q_b=(1-p)P(1-p)+b p$. The operation [leaves exterior observables of the form $a^\dagger(v)a(u)$ unchanged](FromAxioms/ResetGlobal.lean) whenever both modes vanish on the interval.

**The detector.** Measure occupation half the time and report a fair random bit otherwise. The [click effect](FromAxioms/ResetDetector.lean) has expectation $1/4+\langle f,Q_b f\rangle/2$, giving click probabilities $1/4$ and $3/4$. Every run counts. Fano's inequality gives

$$
I(X;Y)\geq \log 2-h(1/4)\simeq 0.130812 \text{ nats}.
$$

**The mode.** Use the affine interval $0\le x\le1$. For $R>0$ set

$$
x(v)=\frac{1-e^{-Rv}}{1-e^{-R}},\quad J(v)=x'(v),\quad
h(v)=[v(1-v)]^2,\quad m=\int_0^1 h(v)^2\,dv,\quad
f(x(v))=\frac{h(v)}{\sqrt{mJ(v)}}.
$$

Extend the pulse and the mode by zero. Both ends of the pulse have zero value and slope. The [normalization and support proofs](FromAxioms/ResetDetector.lean) use the same interval as the optical calculation.

**The stress.** Evaluate the same $Q_b-P$ on two [Poisson probes](FromAxioms/ResetProbes.lean) centered at $x+t/2$ and $x-t/2$. Both probes use the same frequency cutoff. In $-pP-Pp+pPp+bp$ the last two terms give real contributions. Thus the imaginary part is identical for each bit and for their uniform mixture. The [mode samples](FromAxioms/ResetSampling.lean) converge to $f$ and the [vacuum contractions](FromAxioms/ResetContraction.lean) converge to the required principal values. [Taking this limit and differentiating](FromAxioms/ResetBilinear.lean) at $t=0$ gives the stress throughout the closed interval, including both cuts.

In the $v$ coordinate the imaginary vacuum kernel is $-K_R(v-w)$, with $K_R(t)=\frac{Rt/2}{\sinh(Rt/2)}\frac{1}{2\pi t}$ in the principal-value sense. The resulting formula is

$$
T(x(v))=\frac{\hbar F_R(v)}{J(v)^2},\qquad
F_R(v)=\frac1m\int_0^1 K_R(v-w)
\left[h(v)h'(w)-h'(v)h(w)\right]\,dw .
$$

The numerator contains a factor $v-w$. [After cancellation](FromAxioms/ResetFlux.lean) the integrand extends continuously and $0\le F_R(v)\le 1/(\pi m)$. Lean checks [differentiation with a regulator](FromAxioms/ResetStress.lean), [differentiation of the principal value](FromAxioms/ResetPrincipal.lean), the [common affine frequency cutoff](FromAxioms/ResetDamping.lean) for the vacuum contraction, and the [two Jacobian factors](FromAxioms/ResetAffine.lean). The common affine cutoff is removed before differentiating. The other order uses a translation-invariant cutoff in $v$.

**The area.** Start with $A(0)=1$ and $\theta(0)=0$. Integrating $A'=\theta$ and $\theta'=-8\pi G T$ gives

$$
0<\frac{\Delta A}{4G\hbar}
= 2\pi\int_0^1\frac{1-x(v)}{J(v)}F_R(v)\,dv
\le \frac{2}{Rm}.
$$

The [optical solution](FromAxioms/ResetOptics.lean) is nonexpanding. The bound uses $(1-x(v))/J(v)\le 1/R$. Choose a finite $R$ first. The unweighted affine energy can be very large. For this fixed mode [choose sufficiently small positive $G$](FromAxioms/ResetWeak.lean) so $|8\pi GT|+|\theta|+|1-A|$ stays uniformly below any requested tolerance and $A$ stays positive. This order of choices is essential.

**Scope.** [The exact target check](CheckSheetSignal.lean) applies `LocalReset.continuum_counterexample` to a single transverse ray of unit weight. The [experiment](FromAxioms/ResetExperiment.lean) uses the mixture's point-split stress in the focusing equation and the two messages' detector probabilities in the mutual information. The model allows a channel on the algebra of the whole interval. It assigns stress to the outgoing field. A requirement to include the preparation device, its supply of pure auxiliary states or the detector in the gravitational source would change the problem. This calculation does not implement those devices in spacetime, derive the chiral field from microscopic axioms, or solve nonlinear four-dimensional gravity.

## Incoming packets with a local detector

Use the covariance description of a free complex chiral fermion on a null line. Frequencies are in cycles per unit affine length. The vacuum fills negative frequencies. A pure gauge-invariant quasi-free state is specified by its occupied orthogonal projection, and a normalized detector mode reads out its occupation. See the [free Dirac field construction](https://ir.cwi.nl/pub/31292/31292.pdf) and the [quasi-free state convention](https://arxiv.org/abs/1509.00450).

1. Split a real, smooth, compactly supported test $g$ with nonzero integral into its positive and negative frequency parts $p$ and $q$. They have equal norms and finite energy moments of every order. The jump at frequency zero prevents $p$ from having compact support. Pick a closed interval outside the support of $g$ where a smooth detector $v$ in the interior has nonzero overlap with $p$. There $q=-p$. The detector and interval are fixed before choosing the bit.
2. With probability one half each, add the normalized particle $p$ or remove the normalized occupied orbital $q$. The two projections are $P+|p⟩⟨p|/‖p‖²$ and $P-|q⟩⟨q|/‖q‖²$, where $P$ fills the sea. For the same detector their click probabilities differ by $2|⟨v,p⟩|²/(‖v‖²‖p‖²)>0$. A fair coin replaces half the readings. Every run counts. The resulting error lies strictly between zero and one half, so Fano's inequality gives strictly positive classical mutual information.
3. [The smearing identity](FromAxioms/SheetKernel.lean) relates those projections to the vacuum-subtracted two-point kernels for arbitrary Schwartz tests. Their mean vanishes throughout a neighborhood of the closed interval. Point splitting gives zero mean null stress there. In fact [each message separately](FromAxioms/FermionStress.lean) has zero null stress on the interval.
4. Parameterize the interval by $s$ from zero to one. With unit transverse area the solution $A(s)=1-δs$ has expansion $-δ$ at first order. It solves the linearized focusing equation with the calculated source. Choose any sufficiently small positive $δ$ below $4Gℏ$ times the received information. This yields a strictly contracting sheet and violates the upper bound.

[CheckSheetSignal.lean](CheckSheetSignal.lean) applies this experiment to the exact inequality in `UnsolvedTargets.imperfectDecoding`. The field model takes the free chiral covariance, mode occupation and point-split stress as its physical definitions. The transverse profile is uniform. The proof does not construct a four-dimensional source that prepares the packets inside a bounded region or solve nonlinear gravitational evolution.

## The corrected statement

Write $s$ for a lower bound on the mean vacuum-subtracted entropy of the **individual** signals. In nats the estimate is

$$
\log W-h(ε)-ε\log(W-1) \le I(X;Y) \le \frac{ΔA}{4Gℏ}-s.
$$

`NullSlab.corrected_readout` combines Fano, Holevo, vacuum subtraction and focusing. It needs convergence of the finite detector probabilities, the modular energy and the lower estimate on the entropy shift. The two absolute entropies may diverge. For a unital encoder, data processing relative to the identity gives $s=0$ as a valid lower bound. This includes local unitary encodings.

The distinction between an ensemble entropy and the information of a measurement appears in [Bousso, Eq. 19 and footnote 2](https://arxiv.org/pdf/1611.05821). The [quantum covariant entropy bound](https://arxiv.org/abs/1404.5635) concerns vacuum-subtracted entropy. The counterexample respects that distinction.
