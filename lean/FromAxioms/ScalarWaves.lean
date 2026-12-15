import FromAxioms.FourierDirac
import FromAxioms.RadiativeModes
import FromAxioms.ExchangeEquation

/-!
# Scalar external lines from differential operators

Act on arbitrary finite Fourier fields with the gauge-covariant
Klein–Gordon operator and the linearized metric wave operator. Both
insertions arise from differentiation of the field equation. The
charged equation retains its term quadratic in the potential.
-/
namespace FromAxioms.ScalarWaves
noncomputable section
open FourierDirac QEDScattering Forces PremiseLinks ScalarExchange
open Complex (I)
open AddMonoidAlgebra

def D (g z : ℝ) (q a : Four) (i : Fin 4) (φ : A) :=
  QEDGauge.cov partialD (embed (I * (z*g : ℝ))) (background q a) i φ

def charged (g m : ℝ) (q a : Four) (φ : A) (z : ℝ) : A :=
  embed ((m : ℂ)^2) * φ -
    ∑ i, embed (sgn i) * D g z q a i (D g z q a i φ)

theorem D_mode (g z : ℝ) (q a : Four) (i : Fin 4) (φ : A) (r : Four) :
    (D g z q a i φ).coeff r = I * (r i * φ.coeff r - z * g * a i * φ.coeff (r-q)) := by
  rw [D, QEDGauge.cov, coeff_sub, Finsupp.sub_apply, at_frequency, mul_assoc (embed _),
    constant_mul, background, coeff_single_mul_apply, show -q+r = r-q by abel]
  push_cast
  ring

theorem second (g z : ℝ) (q a : Four) (i : Fin 4) (φ : A) (r : Four) :
    (D g z q a i (D g z q a i φ)).coeff r =
      -(r i * (r i : ℂ)) * φ.coeff r +
      z * g * ((r-q+r) i * (a i : ℂ)) * φ.coeff (r-q) -
      (z : ℂ)^2 * (g : ℂ)^2 * (a i * (a i : ℂ)) * φ.coeff (r-q-q) := by
  rw [D_mode, D_mode, D_mode]
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem dot_sum (x y : Four) :
    (minkowski x y : ℂ) = ∑ i, (sgn i : ℂ) * x i * y i := by
  rw [← RadiativeModes.dot_eq, kdot]
  push_cast
  rfl

theorem charged_mode (g m z : ℝ) (q a : Four) (φ : A) (r : Four) :
    (charged g m q a φ z).coeff r = kinetic m r * φ.coeff r -
      z * (scalarVertex minkowski g (r-q) r a : ℂ) * φ.coeff (r-q) +
      (z : ℂ)^2 * (g : ℂ)^2 * minkowski a a * φ.coeff (r-q-q) := by
  simp only [charged, coeff_sub, Finsupp.sub_apply, constant_mul, coeff_sum,
    Finsupp.finsetSum_apply, second, kinetic, TreeResponse.coupled, zero_mul, zero_smul,
    add_zero, scalarVertex, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, dot_sum]
  rw [add_mul, add_comm (_ * φ.coeff r) _, add_sub_assoc, add_assoc, sub_eq_add_neg]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The divergence of the inverse-metric perturbation times the
gradient. For trace-free perturbations the density has zero derivative. -/
def divergence (E : MetricVertex.Polarization) (q : Four) (φ : A) :=
  ∑ i, ∑ j, embed (LinearMap.BilinForm.toMatrix' E i j : ℝ) *
    partialD i (single q 1 * partialD j φ)

def metric (g m : ℝ) (q : Four) (E : MetricVertex.Polarization) (φ : A) (z : ℝ) :=
  charged 0 m q 0 φ 0 + embed (2*z*g : ℝ) * divergence E q φ

theorem divergence_mode (E : MetricVertex.Polarization) (q : Four) (φ : A) (r : Four) :
    (divergence E q φ).coeff r = -(E r (r-q) : ℂ) * φ.coeff (r-q) := by
  have h := Matrix.toBilin'_apply (LinearMap.BilinForm.toMatrix' E) r (r-q)
  rw [Matrix.toBilin'_toMatrix'] at h
  rw [h]
  simp only [divergence, coeff_sum, Finsupp.finsetSum_apply, constant_mul, at_frequency,
    coeff_single_mul_apply, one_mul, show -q+r = r-q by abel, Complex.ofReal_sum,
    Complex.ofReal_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  rw [Complex.I_sq]
  ring

theorem metric_mode (g m z : ℝ) (q : Four) (E : MetricVertex.Polarization)
    (hs : ∀ x y, E x y = E y x) (φ : A) (r : Four) :
    (metric g m q E φ z).coeff r = kinetic m r * φ.coeff r -
      z * (gravitonVertex g E (r-q) r : ℂ) * φ.coeff (r-q) := by
  rw [metric, coeff_add, Finsupp.add_apply, charged_mode, constant_mul, divergence_mode,
    gravitonVertex, hs (r-q) r]
  push_cast
  ring

/-- Read a vertex from a mode of the differential equation. -/
def insertion (L : A → ℝ → A) (p r : Four) :=
  -deriv (fun z => (L (single p 1) z).coeff r) 0

theorem photon (g m : ℝ) (p r a : Four) :
    insertion (charged g m (r-p) a) p r = (scalarVertex minkowski g p r a : ℂ) := by
  let C := kinetic m r * (single p (1 : ℂ)).coeff r
  let V : ℂ := scalarVertex minkowski g p r a
  let B := (g : ℂ)^2 * minkowski a a * (single p (1 : ℂ)).coeff (p-(r-p))
  have he (z : ℝ) : (charged g m (r-p) a (single p 1) z).coeff r =
      C - (z : ℂ) * V + (z : ℂ)^2 * B := by
    rw [charged_mode, sub_sub_cancel, coeff_single, Finsupp.single_eq_same, mul_one]
    unfold C V B
    simp only [coeff_single]
    ring
  have hd := ((hasDerivAt_const (0 : ℝ) C).sub (Complex.ofRealCLM.hasDerivAt.mul_const V)).add
    ((Complex.ofRealCLM.hasDerivAt.pow 2).mul_const B)
  rw [insertion, funext he]
  have he' : HasDerivAt (fun z : ℝ => C - (z : ℂ) * V + (z : ℂ)^2 * B) (-V) 0 := by
    simpa using! hd
  rw [he'.deriv, neg_neg]


theorem graviton (g m : ℝ) (p r : Four) (E : MetricVertex.Polarization)
    (hs : ∀ x y, E x y = E y x) :
    insertion (metric g m (r-p) E) p r = (gravitonVertex g E p r : ℂ) := by
  let C := kinetic m r * (single p (1 : ℂ)).coeff r
  let V : ℂ := gravitonVertex g E p r
  have he (z : ℝ) : (metric g m (r-p) E (single p 1) z).coeff r = C - (z : ℂ) * V := by
    have h : (single p (1 : ℂ)).coeff p = 1 := by simp
    rw [metric_mode _ _ _ _ _ hs, sub_sub_cancel, h, mul_one]
  have hd : HasDerivAt (fun z : ℝ => C - (z : ℂ) * V) (-V) 0 := by
    simpa using! (hasDerivAt_const (0 : ℝ) C).sub (Complex.ofRealCLM.hasDerivAt.mul_const V)
  rw [insertion, funext he, hd.deriv, neg_neg]

/-- For traceless waves the inverse-metric operator has precisely the
first variation of the action with its full metric volume element. -/
theorem metric_action (g m : ℝ) (p r : Four) (E : MetricVertex.Polarization)
    (hs : ∀ x y, E x y = E y x) (ht : Soft.metricTrace E = 0) :
    insertion (metric g m (r-p) E) p r =
      Complex.ofReal (deriv (TreeResponse.inMetric minkowski E
        (MetricVertex.density g E) g m p r) 0) := by
  rw [graviton _ _ _ _ _ hs, (MetricVertex.vertex _ hs ht _ _ _ _).deriv]


/-- Read both quadratures using only the two field operators. -/
def vectorWave (e : TreePoles.V) : Emission.Vertex := fun g m p r =>
  insertion (charged g m (r-p) (fun i => (e i).re)) p r +
    insertion (charged g m (r-p) (fun i => (e i).im)) p r * I

def tensorWave (e : TreePoles.V) : Emission.Vertex := fun g m p r =>
  insertion (metric g m (r-p) (Emission.tensor e Complex.reLm)) p r +
    insertion (metric g m (r-p) (Emission.tensor e Complex.imLm)) p r * I

theorem vectorWave_eq (e : TreePoles.V) : vectorWave e = Emission.photon e := by
  funext g m p r
  simp only [vectorWave, photon, Emission.photon,
    (TreeResponse.minimal_scalar _ minkowski_symm _ _ _ _ _).deriv]

theorem tensorWave_eq {e : TreePoles.V} (ht : HigherSpin.mink e e = 0) :
    tensorWave e = Emission.gravity e := by
  funext g m p r
  have h (f : ℂ →ₗ[ℝ] ℝ) : Soft.metricTrace (Emission.tensor e f) = 0 := by
    rw [Emission.trace, ht, map_zero]
  rw [tensorWave, metric_action _ _ _ _ _ (Emission.symm _ _) (h _),
    metric_action _ _ _ _ _ (Emission.symm _ _) (h _)]
  rfl

end
end FromAxioms.ScalarWaves
