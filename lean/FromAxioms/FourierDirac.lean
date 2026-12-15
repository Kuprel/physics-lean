import FromAxioms.ComptonResponse

/-!
# From the covariant Dirac equation to momentum-space insertions

Realize the differential algebra by finite Fourier sums. Wave vectors
add under multiplication and differentiation multiplies each coefficient
by i p. Work with arbitrary finite sums of spinor modes, without assuming
a derivative rule for the incoming state.
-/

namespace FromAxioms.FourierDirac
noncomputable section
open Matrix AddMonoidAlgebra QEDScattering ComptonResponse
open Complex (I)
abbrev A := AddMonoidAlgebra ℂ Four
def embed : ℂ →+* A := singleZeroRingHom

def multiplier (μ : Fin 4) (x : A) : A :=
  ofCoeff (Finsupp.onFinset x.coeff.support (fun p => I * p μ * x.coeff p)
    (fun _ hp => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)))

@[simp] theorem symbol (μ : Fin 4) (x : A) (p : Four) :
    (multiplier μ x).coeff p = I * p μ * x.coeff p := rfl

def linear (μ : Fin 4) : A →ₗ[ℝ] A where
  toFun := multiplier μ
  map_add' := by
    intro x y
    apply AddMonoidAlgebra.ext
    ext1 p
    simp [mul_add]
  map_smul' := by
    intro c x
    apply AddMonoidAlgebra.ext
    ext1 p
    simp [Complex.real_smul]
    ring

theorem single_rate (μ : Fin 4) (p : Four) (a : ℂ) :
    linear μ (single p a) = single p (I * p μ * a) := by
  apply AddMonoidAlgebra.ext
  ext1 r
  change (multiplier μ _).coeff r = _
  rw [symbol, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split
  · subst r; rfl
  · ring

def partialD (μ : Fin 4) : Derivation ℝ A A :=
  Derivation.mk' (linear μ) (by
    intro x y
    simp only [smul_eq_mul]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul, mul_add]; abel
    | single p a =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add c d hc hd => rw [mul_add, map_add, hc, hd, map_add, add_mul, mul_add]; abel
      | single q b =>
        rw [single_mul_single, single_rate, single_rate, single_rate, single_mul_single,
          single_mul_single, add_comm q p, ← AddMonoidAlgebra.single_add]
        simp only [Pi.add_apply, Complex.ofReal_add]
        congr 1
        ring)

@[simp] theorem at_frequency (μ : Fin 4) (x : A) (r : Four) :
    (partialD μ x).coeff r = I * r μ * x.coeff r := rfl

theorem constants (μ : Fin 4) (a : ℂ) : partialD μ (embed a) = 0 := by
  change linear μ (single 0 a) = 0
  rw [single_rate]
  simp

theorem commute : Curvature.Commuting partialD := by
  intro i j x
  apply AddMonoidAlgebra.ext
  ext1 p
  simp only [at_frequency]
  ring

theorem constant_mul (a : ℂ) (x : A) (r : Four) :
    (embed a * x).coeff r = a * x.coeff r := by
  change (single 0 a * x).coeff r = _
  rw [coeff_single_mul_apply, neg_zero, zero_add]

def spectrum (ψ : QEDGauge.Spinor A) : Waves := fun r i => (ψ i).coeff r

def background (q a : Four) : Fin 4 → A := fun μ => single q (a μ : ℂ)

theorem derivative_mode (e : ℝ) (q a : Four) (ψ : QEDGauge.Spinor A)
    (r : Four) (μ i : Fin 4) :
    (QEDGauge.D partialD (embed (I * e)) (background q a) μ ψ i).coeff r =
      I * r μ * spectrum ψ r i - I * e * (a μ * spectrum ψ (r-q) i) := by
  rw [QEDGauge.D, QEDGauge.cov, coeff_sub, Finsupp.sub_apply, at_frequency,
    mul_assoc (embed _), constant_mul, background, coeff_single_mul_apply,
    show -q + r = r - q by abel]
  rfl


def residual (m e : ℝ) (P : Fin 4 → A) (ψ : QEDGauge.Spinor A) :=
  QEDGauge.dirac partialD embed (embed (I * e)) P ψ + embed m • ψ

/-- The insertion in the Compton calculation is exactly the Fourier
coefficient of the potential term, on an arbitrary finite superposition. -/
theorem equation (m e : ℝ) (q a : Four) (ψ : QEDGauge.Spinor A) (r : Four) :
    spectrum (residual m e (background q a) ψ) r =
      I • (dirac m r *ᵥ spectrum ψ r - (e : ℂ) • perturb m q a (spectrum ψ) r) := by
  have he (μ i : Fin 4) :
      ((QEDGauge.gamma embed μ *ᵥ
        QEDGauge.D partialD (embed (I * e)) (background q a) μ ψ) i).coeff r =
        I * (r μ * (Soft.gam μ *ᵥ spectrum ψ r) i -
          e * (a μ * (Soft.gam μ *ᵥ spectrum ψ (r-q)) i)) := by
    simp only [Matrix.mulVec, dotProduct, QEDGauge.gamma, Matrix.map_apply, coeff_sum,
      Finsupp.finsetSum_apply, constant_mul, derivative_mode, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp : perturb m q a (spectrum ψ) r = Soft.slash Soft.gam a *ᵥ spectrum ψ (r-q) := by
    change DiracModes.insertion m (r-q) a *ᵥ _ = _
    rw [DiracModes.vertex]
  funext i
  change ((residual m e (background q a) ψ) i).coeff r = _
  rw [residual, Pi.add_apply, coeff_add, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
    constant_mul, QEDGauge.dirac, Finset.sum_apply, coeff_sum, Finsupp.finsetSum_apply,
    hp, dirac, sub_mulVec, smul_mulVec, one_mulVec]
  simp only [he, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, DiracModes.slash_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ + (m : ℂ) * spectrum ψ r i = _
  linear_combination ((m : ℂ) * spectrum ψ r i) * Complex.I_sq

theorem mode_nonzero (p : Four) : (single p 1 : A) ≠ 0 := single_ne_zero.mpr one_ne_zero

theorem single_spectrum (p : Four) (u : Spinor) :
    spectrum (fun i => single p (u i)) = incoming p u := by
  funext r i
  by_cases h : r = p
  · simp [spectrum, incoming, h]
  · simp [spectrum, incoming, h]

theorem injective : Function.Injective spectrum := by
  intro f g h
  funext i
  apply AddMonoidAlgebra.ext
  ext1 p
  exact congrFun (congrFun h p) i

abbrev SpinField := QEDGauge.Spinor A

def coefficients : SpinField →ₗ[ℂ] Waves where
  toFun := spectrum
  map_add' := by intros; funext r i; simp [spectrum]
  map_smul' := by intros; funext r i; simp [spectrum]

/-- Remove the free equation and its common phase. -/
def coupling (m : ℝ) (P : Fin 4 → A) (ψ : SpinField) :=
  I • (residual m 1 P ψ - residual m 1 0 ψ)

theorem coupling_eq (m : ℝ) (q a : Four) (ψ : SpinField) :
    coefficients (coupling m (background q a) ψ) = perturb m q a (coefficients ψ) := by
  have h₀ : background q 0 = 0 := by funext i; simp [background]
  rw [coupling, map_smul, map_sub]
  change I • (spectrum _ - spectrum _) = _
  funext r
  rw [Pi.smul_apply, Pi.sub_apply, ← h₀, equation, equation]
  have hz : perturb m q 0 (spectrum ψ) r = 0 := by
    change DiracModes.insertion m (r-q) 0 *ᵥ _ = _
    rw [DiracModes.insertion, sub_zero, sub_self, Matrix.zero_mulVec]
  rw [hz, smul_zero, sub_zero, Complex.ofReal_one, one_smul, ← smul_sub, smul_smul, ← sq,
    Complex.I_sq, neg_one_smul]
  change _ = perturb m q a (spectrum ψ) r
  abel

end
end FromAxioms.FourierDirac
