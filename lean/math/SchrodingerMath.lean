import math.Continuity

/-!
# Schrödinger's equation as a classification of one-parameter groups

Here the parameter is a real number. The generator is an element of a
complete complex normed star algebra. No system of preparations, clock,
or identification of the generator with a physical observable is used.
-/
namespace Theory.SchrodingerMath
noncomputable section
open Complex NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The initial value problem for a constant left multiplier. -/
def Solves (H : A) (U : ℝ → A) : Prop :=
  U 0 = 1 ∧ ∀ t, HasDerivAt U (-(I • H) * U t) t

def propagator (H : A) (t : ℝ) : A := exp (t • (-(I • H)))

theorem solves_exp (H : A) : Solves H (propagator H) := by
  refine ⟨by simp [propagator],fun t => ?_⟩
  exact hasDerivAt_exp_smul_const' (-(I • H)) t

theorem inverse (H : A) (t : ℝ) : propagator H t * propagator H (-t) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  unfold propagator
  rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

theorem inverse_deriv (H : A) (t : ℝ) :
    HasDerivAt (fun s => propagator H (-s)) (propagator H (-t) * (I • H)) t := by
  have h := hasDerivAt_exp_smul_const (I • H) t
  simpa only [propagator,neg_smul,smul_neg,neg_neg] using h

/-- Differentiating the product with the inverse exponential avoids
dividing by an operator or assuming its eigenvectors form a basis. -/
theorem solves_iff (H : A) (U : ℝ → A) : Solves H U ↔ U = propagator H := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ solves_exp H⟩
  let F (t : ℝ) := propagator H (-t) * U t
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    refine ((inverse_deriv H t).mul (h.2 t)).congr_deriv ?_
    simp only [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  funext t
  have hc : F t = 1 := by
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0]
    simp [F, h.1, (solves_exp H).1]
  calc
    U t = (propagator H t * propagator H (-t)) * U t := by rw [inverse,one_mul]
    _ = propagator H t * F t := mul_assoc _ _ _
    _ = propagator H t := by rw [hc,mul_one]

omit [CompleteSpace A] in
theorem generator_unique {H K : A} {U : ℝ → A}
    (h : Solves H U) (k : Solves K U) : H = K := by
  have e := (h.2 0).unique (k.2 0)
  rw [h.1,mul_one,mul_one,neg_inj] at e
  exact smul_right_injective A I_ne_zero e

/-- The commutator equation for an arbitrary element of the algebra. -/
def Conjugates (H X : A) (Y : ℝ → A) : Prop :=
  Y 0 = X ∧ ∀ t, HasDerivAt Y (-(I • (H * Y t - Y t * H))) t

def transport (H X : A) (t : ℝ) := propagator H t * X * propagator H (-t)

/-- The von Neumann equation and its unique solution. No sign or
normalization condition on the initial operator is needed. -/
theorem von_neumann (H X : A) (Y : ℝ → A) :
    Conjugates H X Y ↔ Y = transport H X := by
  constructor
  · intro h
    let G (t : ℝ) := propagator H (-t) * Y t * propagator H t
    have hd (t : ℝ) : HasDerivAt G 0 t := by
      refine (((inverse_deriv H t).mul (h.2 t)).mul (solves_exp H |>.2 t)).congr_deriv ?_
      simp only [Pi.mul_apply, neg_mul, mul_neg, add_mul, mul_sub, sub_mul, smul_sub,
        mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    funext t
    have hc : G t = X := by
      rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0]
      simp [G,h.1,(solves_exp H).1]
    change Y t = propagator H t * X * propagator H (-t)
    rw [← hc]
    unfold G
    rw [← mul_assoc, ← mul_assoc, inverse, one_mul, mul_assoc, inverse, mul_one]
  · rintro rfl
    refine ⟨by simp [transport,(solves_exp H).1],fun t => ?_⟩
    refine ((((solves_exp H).2 t).mul_const X).mul (inverse_deriv H t)).congr_deriv ?_
    simp only [transport,neg_mul,smul_sub,mul_smul_comm,smul_mul_assoc,mul_assoc]
    abel

variable [StarRing A] [StarModule ℂ A] [ContinuousStar A]

/-- Regularity only at the identity is enough. -/
structure GroupCurve (U : ℝ → A) : Prop where
  add : ∀ s t, U (s+t) = U s * U t
  unitary : ∀ t, star (U t) * U t = 1
  at_zero : ContinuousAt U 0

omit [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [ContinuousStar A] in
theorem GroupCurve.zero {U : ℝ → A} (h : GroupCurve U) : U 0 = 1 := by
  calc
    U 0 = (star (U 0) * U 0) * U 0 := by rw [h.unitary,one_mul]
    _ = 1 := by rw [mul_assoc,← h.add,zero_add,h.unitary]

theorem group_of_selfAdjoint {H : A} (h : star H = H) :
    GroupCurve (propagator H) := by
  obtain ⟨ha,hu,hc⟩ := Continuity.exponential_family_meets_assumptions H h
  exact ⟨ha,hu,hc.continuousAt⟩

/-- A bijective correspondence. The forward direction derives
differentiability and a unique self-adjoint generator. The reverse
direction recovers unitarity, composition and continuity from the ODE. -/
theorem schrodinger (U : ℝ → A) :
    GroupCurve U ↔ ∃! H : A, star H = H ∧ Solves H U := by
  constructor
  · intro h
    obtain ⟨H,hh,hd⟩ := Continuity.schrodinger_from_continuity_at_zero U h.add h.unitary h.at_zero
    have sol : Solves H U := ⟨h.zero,hd⟩
    exact ⟨H,⟨hh,sol⟩,fun K hk => generator_unique hk.2 sol⟩
  · rintro ⟨H,⟨hh,sol⟩,_⟩
    rw [(solves_iff H U).mp sol]
    exact group_of_selfAdjoint hh

theorem exponential (U : ℝ → A) :
    GroupCurve U ↔ ∃! H : A, star H = H ∧ ∀ t, U t = exp (t • (-(I • H))) := by
  rw [schrodinger]
  simp only [solves_iff,funext_iff,propagator]

theorem adjoint {H : A} (h : star H = H) (t : ℝ) :
    star (propagator H t) = propagator H (-t) := by
  calc
    _ = star (propagator H t) * (propagator H t * propagator H (-t)) := by rw [inverse,mul_one]
    _ = _ := by rw [← mul_assoc,(group_of_selfAdjoint h).unitary,one_mul]

/-- In particular the entire star algebra evolves by conjugation. -/
theorem conjugation {H : A} (h : star H = H) (X : A) (Y : ℝ → A) :
    Conjugates H X Y ↔ ∀ t, Y t = propagator H t * X * star (propagator H t) := by
  rw [von_neumann,funext_iff]
  simp only [transport,adjoint h]

end
end Theory.SchrodingerMath
