import FromAxioms.OpticalPhase

/-!
# The two leading orders of Maxwell's equation

Write the potential as u times a, with ∂ᵢu = z kᵢ u. For an oscillatory
phase S one takes u = exp(iωS), z = iω and k = dS. The product formula
is exact and also works over a real differential algebra. The coefficients
below are those of the Lorenz gauge and the gauge-fixed Maxwell operator.
-/
namespace FromAxioms.MaxwellOptics
open Matrix Curvature Maxwell OpticalPhase
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
variable (g q : Matrix (Fin n) (Fin n) A)

def transport (k a : Fin n → A) (d : Fin n) :=
  2 * along δ Γ q k a d + covDiv δ Γ q k * a d

def wave (a : Fin n → A) (d : Fin n) :=
  boxCo δ Γ q a d - ricciCo δ Γ q a d

theorem scaled (u : A) (a : Fin n → A) (i d : Fin n) :
    nablaCo δ Γ i (u • a) d = δ i u * a d + u * nablaCo δ Γ i a d := by
  simp only [nablaCo, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, mul_sub, Finset.mul_sum]
  have h : ∑ j, Γ i j d * (u * a j) = ∑ j, u * (Γ i j d * a j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

theorem gauge (hs : qᵀ = q) (k a : Fin n → A) (z u : A)
    (hu : ∀ i, δ i u = u * z * k i) :
    covDiv δ Γ q (u • a) = u * (covDiv δ Γ q a + z * pair q k a) := by
  rw [swap q hs k a]
  simp only [covDiv, scaled, hu, pair, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem div_product (k a : Fin n → A) (d : Fin n) :
    divergence δ Γ q (outer k a) d =
      covDiv δ Γ q k * a d + along δ Γ q k a d := by
  simp only [divergence, tensor_rule, covDiv, along, pair, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

theorem div_phase (hs : qᵀ = q) (k : Fin n → A) (M : Matrix (Fin n) (Fin n) A)
    (z u : A) (hu : ∀ i, δ i u = u * z * k i) (d : Fin n) :
    divergence δ Γ q (u • M) d =
      u * divergence δ Γ q M d + u * z * pair q k (fun i => M i d) := by
  rw [swap q hs k]
  simp only [divergence, nablaLow_smul, hu, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pair, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem wave_phase (hs : qᵀ = q) (k a : Fin n → A) (z u : A)
    (hz : ∀ i, δ i z = 0) (hu : ∀ i, δ i u = u * z * k i) (d : Fin n) :
    wave δ Γ q (u • a) d =
      u * (wave δ Γ q a d + z * transport δ Γ q k a d + z^2 * pair q k k * a d) := by
  have hgrad : gradCo δ Γ (u • a) = u • gradCo δ Γ a + (u * z) • outer k a := by
    ext i j
    simp only [gradCo_apply, scaled, hu, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, outer]
    ring
  have huz : ∀ i, δ i (u * z) = u * z * z * k i := by
    intro i
    rw [Derivation.leibniz, hz, hu, smul_eq_mul, smul_eq_mul]
    ring
  have hr : ricciCo δ Γ q (u • a) d = u * ricciCo δ Γ q a d := by
    simp only [ricciCo, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpair : pair q k (fun i => outer k a i d) = pair q k k * a d := by
    simp only [pair, outer, Finset.sum_mul, mul_assoc]
  rw [wave, boxCo, hgrad, divergence_add, div_phase δ Γ q hs k _ z u hu,
    div_phase δ Γ q hs k _ z _ huz, hr, div_product δ Γ q, hpair, wave, boxCo, transport]
  simp only [gradCo_apply, along]
  ring


open Polynomial

/-- Residuals for the first two amplitudes, after multiplying the ansatz by
one power of frequency, so it reads u • (z • a + b). -/
noncomputable def gaugeSeries (k a b : Fin n → A) : A[X] :=
  C (pair q k a) * X^2 + C (covDiv δ Γ q a + pair q k b) * X + C (covDiv δ Γ q b)

noncomputable def waveSeries (k a b : Fin n → A) (d : Fin n) : A[X] :=
  C (pair q k k * a d) * X^3 +
  C (transport δ Γ q k a d + pair q k k * b d) * X^2 +
  C (wave δ Γ q a d + transport δ Γ q k b d) * X + C (wave δ Γ q b d)

/-- Evaluation recovers precisely the Maxwell operator plus the derivative
of the Lorenz gauge residual, including the order-zero curvature term. -/
theorem expansion (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (k a b : Fin n → A) (z u : A) (hz : ∀ i, δ i z = 0) (hu : ∀ i, δ i u = u * z * k i)
    (d : Fin n) :
    let P := (u*z) • a + u • b
    covDiv δ Γ q P = u * (gaugeSeries δ Γ q k a b).eval z ∧
    current δ Γ q (fieldStrength δ P) d + δ d (covDiv δ Γ q P) =
      u * (waveSeries δ Γ q k a b d).eval z := by
  have hs := inverse_symm g q hg hi
  have huz : ∀ i, δ i (u * z) = u * z * z * k i := by
    intro i
    rw [Derivation.leibniz, hz, hu, smul_eq_mul, smul_eq_mul]
    ring
  intro P
  constructor
  · unfold P
    rw [covDiv_add, gauge δ Γ q hs k _ z _ huz, gauge δ Γ q hs k _ z _ hu]
    simp only [gaugeSeries, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  · have add : current δ Γ q (fieldStrength δ P) d + δ d (covDiv δ Γ q P) =
        wave δ Γ q ((u*z) • a) d + wave δ Γ q (u • b) d := by
      rw [current_commuted_form δ Γ g q hd ht hg hi hc]
      unfold P wave
      rw [boxCo_add, ricciCo_add]
      ring
    rw [add, wave_phase δ Γ q hs k _ z _ hz huz, wave_phase δ Γ q hs k _ z _ hz hu]
    simp only [waveSeries, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring

/-- On a patch with a nonvanishing leading amplitude, agreement through
transport order forces transversality, the null cone, affine geodesic
motion and the polarization transport law. The correction b is arbitrary. -/
theorem rays (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (S : A) (a b : Fin n → A)
    (ha : ∀ f : A, (∀ d, f * a d = 0) → f = 0)
    (lorenz : (gaugeSeries δ Γ q (grad δ S) a b).natDegree ≤ 1)
    (vacuum : ∀ d, (waveSeries δ Γ q (grad δ S) a b d).natDegree ≤ 1) :
    let k := grad δ S
    pair q k a = 0 ∧ pair q k k = 0 ∧
    (∀ d, along δ Γ q k k d = 0) ∧
    ∀ d, 2 * along δ Γ q k a d = -(covDiv δ Γ q k * a d) := by
  let k := grad δ S
  have h : pair q k k = 0 := by
    apply ha
    intro d
    have top := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (vacuum d) (by decide : 1 < 3))
    simp only [waveSeries, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at top
    simpa using top
  refine ⟨?_, h, geodesic δ Γ g q hd ht hg hi hc S h, ?_⟩
  · have top := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt lorenz (by decide : 1 < 2))
    simpa [gaugeSeries, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using top
  · intro d
    have next := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (vacuum d) (by decide : 1 < 2))
    apply eq_neg_of_add_eq_zero_left
    simp only [waveSeries, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at next
    change pair q (grad δ S) (grad δ S) = 0 at h
    simpa [h, transport] using next

end FromAxioms.MaxwellOptics
