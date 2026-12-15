import FromAxioms.FirstVariation

/-!
# The Euler–Lagrange equations from compactly supported variations

Split the derivative of the Lagrangian into its field and gradient slots.
The pointwise identity retains the boundary current. Its divergence
integrates to zero for compact variations. Scalar tests in every field
direction then give the pointwise equations, including the converse.
-/
namespace FromAxioms.FieldEuler

open FieldAction MeasureTheory
open scoped ContDiff
noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Current (n : ℕ) := Fin n → X n → ℝ

def div (J : Current n) (x : X n) := ∑ i, fderiv ℝ (J i) x (axis i)

def slot (i : Fin n) : V →L[ℝ] Jet n V :=
  (ContinuousLinearMap.inr ℝ V (Fin n → V)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => V) i)

variable (L : Jet n V → ℝ) (u w : X n → V)

def partialField (x : X n) : V →L[ℝ] ℝ :=
  (fderiv ℝ L (jet u x)).comp (ContinuousLinearMap.inl ℝ V (Fin n → V))

def momentum (i : Fin n) (x : X n) : V →L[ℝ] ℝ :=
  (fderiv ℝ L (jet u x)).comp (slot i)

def euler (x : X n) : V →L[ℝ] ℝ :=
  partialField L u x - ∑ i, fderiv ℝ (momentum L u i) x (axis i)

def boundary : Current n := fun i x => momentum L u i x (w x)

def Stationary := ∀ v : X n → V, ContDiff ℝ ∞ v → HasCompactSupport v →
  HasDerivAt (changeInAction L u v) 0 0

theorem decompose (x : X n) :
    variation L u w x = partialField L u x (w x) +
      ∑ i, momentum L u i x (fderiv ℝ w x (axis i)) := by
  have h : jet w x = (w x,0) + ∑ i, slot i (fderiv ℝ w x (axis i)) := by
    apply Prod.ext
    · simp [jet,slot,Prod.fst_sum]
    · ext j
      simp [jet,slot,Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [variation,h,map_add,map_sum]
  rfl

variable {L u w} (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)

include hL hu in
theorem momentum_smooth (i : Fin n) : ContDiff ℝ ∞ (momentum L u i) :=
  ((hL.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).comp (smooth_jet hu)).clm_comp
    contDiff_const

include hL hu in
theorem euler_continuous : Continuous (euler L u) := by
  have h : Continuous (partialField L u) := ((hL.continuous_fderiv (by simp)).comp
    (smooth_jet hu).continuous).clm_comp continuous_const
  exact h.sub (continuous_finsetSum _ fun i _ =>
    ((momentum_smooth hL hu i).continuous_fderiv (by simp)).clm_apply continuous_const)

include hL hu hw in
theorem boundary_smooth (i : Fin n) : ContDiff ℝ ∞ (boundary L u w i) :=
  (momentum_smooth hL hu i).clm_apply hw

include hL hu hw in
theorem local_identity (x : X n) :
    variation L u w x = euler L u x (w x) + div (boundary L u w) x := by
  have e (i : Fin n) :
      fderiv ℝ (boundary L u w i) x (axis i) =
        momentum L u i x (fderiv ℝ w x (axis i)) +
        fderiv ℝ (momentum L u i) x (axis i) (w x) := by
    unfold boundary
    rw [fderiv_clm_apply ((momentum_smooth hL hu i).differentiable (by simp) x)
      (hw.differentiable (by simp) x)]
    rfl
  rw [decompose, euler, sub_apply, sum_apply, div]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  abel

theorem compact_deriv {g : X n → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (v : X n) : Integrable (fun x => fderiv ℝ g x v) ∧ (∫ x, fderiv ℝ g x v) = 0 := by
  have h : Integrable (fun x => fderiv ℝ g x v) := by
    apply ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hk fun x hx => by rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  refine ⟨h,?_⟩
  have t := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using h) (by simpa using hg.continuous.integrable_of_hasCompactSupport hk)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
  simpa using t

include hL hu hw in
theorem by_parts (hk : HasCompactSupport w) :
    HasDerivAt (changeInAction L u w) (∫ x, euler L u x (w x)) 0 := by
  have hi (i : Fin n) := compact_deriv (boundary_smooth hL hu hw i)
    (HasCompactSupport.intro hk fun x hx => by
      unfold boundary
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]) (axis i)
  have hf : Integrable (fun x => euler L u x (w x)) := by
    apply ((euler_continuous hL hu).clm_apply hw.continuous).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hk fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  have d := first_variation L u w hL hu hw hk
  simp_rw [local_identity hL hu hw, div] at d
  rw [integral_add hf (integrable_finsetSum _ fun i _ => (hi i).1),
    integral_finsetSum _ (fun i _ => (hi i).1)] at d
  simpa only [fun i => (hi i).2, Finset.sum_const_zero, add_zero] using d

include hL hu in
theorem stationary_iff : Stationary L u ↔ ∀ x, euler L u x = 0 := by
  constructor
  · intro s
    have test (v : V) : (fun x => euler L u x v) = 0 := by
      have c : Continuous (fun x => euler L u x v) :=
        (euler_continuous hL hu).clm_apply continuous_const
      apply (Continuous.ae_eq_iff_eq volume c continuous_const).mp
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
      intro g hg hk
      let w : X n → V := fun x => g x • v
      have hw : ContDiff ℝ ∞ w := hg.smul contDiff_const
      have kw : HasCompactSupport w := hk.smul_right (f' := fun _ => v)
      simpa only [w,map_smul] using
        (by_parts hL hu hw kw).unique (s w hw kw)
    intro x
    exact ContinuousLinearMap.ext fun v => congrFun (test v) x
  · intro e w hw hk
    simpa only [e, zero_apply, integral_zero] using by_parts hL hu hw hk

end
end FromAxioms.FieldEuler
