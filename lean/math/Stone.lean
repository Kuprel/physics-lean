import Mathlib
import math.Irreducible

/-!
# Stone's theorem for unitary time evolution

Use the convention U(t) = exp(−itH) and units ℏ = 1. Only continuity on
individual vectors is required. Integrals of orbits supply both a dense
domain and test vectors for the reverse inclusion in the adjoint domain.
-/

namespace Theory.Stone

open Filter Topology MeasureTheory Complex
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A strongly continuous one-parameter unitary group. -/
structure Flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  zero : ∀ x, U 0 x = x
  add : ∀ t u x, U (t + u) x = U t (U u x)
  strong : ∀ x, Continuous (fun t => U t x)

variable (F : Flow E)

/-- The full strong derivative domain. -/
def domain : Submodule ℂ E where
  carrier := {x | DifferentiableAt ℝ (fun t => F.U t x) 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change DifferentiableAt ℝ (fun t => F.U t x) 0 at hx
    change DifferentiableAt ℝ (fun t => F.U t y) 0 at hy
    change DifferentiableAt ℝ _ _
    simpa only [map_add, Pi.add_def] using hx.add hy
  smul_mem' c x hx := by
    change DifferentiableAt ℝ (fun t => F.U t x) 0 at hx
    change DifferentiableAt ℝ _ _
    simpa only [map_smul, Pi.smul_def] using (hx.hasDerivAt.const_smul c).differentiableAt

theorem velocity (x : domain F) :
    HasDerivAt (fun t => F.U t x.val) (deriv (fun t => F.U t x.val) 0) 0 :=
  DifferentiableAt.hasDerivAt x.property

/-- A possibly unbounded operator on the Hilbert space. -/
def generator : E →ₗ.[ℂ] E where
  domain := domain F
  toFun :=
    { toFun := fun x => I • deriv (fun t => F.U t x.val) 0
      map_add' := by
        intro x y
        simp only [Submodule.coe_add, map_add, ← smul_add]
        exact congrArg (I • ·) ((velocity F x).add (velocity F y)).deriv
      map_smul' := by
        intro c x
        simp only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
        rw [smul_comm c I]
        exact congrArg (I • ·) ((velocity F x).const_smul c).deriv }

theorem at_zero (x : (generator F).domain) :
    HasDerivAt (fun t => F.U t x.val) (-I • generator F x) 0 := by
  change HasDerivAt _ (-I • I • deriv (fun t => F.U t x.val) 0) _
  rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  exact velocity F x

theorem translate {x v : E} {r : ℝ} (h : HasDerivAt (fun t => F.U t x) v r)
    (s : ℝ) : HasDerivAt (fun t => F.U t x) (F.U s v) (s + r) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have h' := ((F.U s).continuous.tendsto v).comp h
  simpa only [Function.comp_def, add_assoc, F.add, map_sub, ← Complex.coe_smul, map_smul] using h'

theorem schrodinger (x : (generator F).domain) (t : ℝ) :
    HasDerivAt (fun u => F.U u x.val) (-I • F.U t (generator F x)) t := by
  simpa only [add_zero, map_smul] using translate F (at_zero F x) t

theorem domain_iff (x : E) (t : ℝ) :
    x ∈ (generator F).domain ↔ DifferentiableAt ℝ (fun s => F.U s x) t := by
  constructor
  · exact fun hx => (schrodinger F ⟨x, hx⟩ t).differentiableAt
  · intro ht
    change DifferentiableAt ℝ _ _
    simpa only [neg_add_cancel] using (translate F ht.hasDerivAt (-t)).differentiableAt

theorem symmetric : (generator F).IsFormalAdjoint (generator F) := by
  intro x y
  have h := (at_zero F x).inner ℂ (at_zero F y)
  simp only [LinearIsometryEquiv.inner_map_map, F.zero, inner_smul_right, inner_smul_left,
    map_neg, Complex.conj_I, neg_neg] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) (⟪x.val, y.val⟫_ℂ))
  apply mul_left_cancel₀ I_ne_zero
  linear_combination hz

variable [CompleteSpace E]

/-- Smearing with the indicator of an interval, with orientation for negative t. -/
def primitive (x : E) (t : ℝ) := ∫ s in (0 : ℝ)..t, F.U s x

theorem fundamental (x : E) (t : ℝ) :
    HasDerivAt (primitive F x) (F.U t x) t :=
  intervalIntegral.integral_hasDerivAt_right ((F.strong x).intervalIntegrable _ _)
    ((F.strong x).stronglyMeasurableAtFilter _ _) (F.strong x).continuousAt

theorem slide (x : E) (t s : ℝ) :
    F.U s (primitive F x t) = primitive F x (s + t) - primitive F x s := by
  let A := (F.U s).toContinuousLinearEquiv.toContinuousLinearMap
  change A (∫ u in (0 : ℝ)..t, F.U u x) = _
  rw [← A.intervalIntegral_comp_comm ((F.strong x).intervalIntegrable _ _)]
  change (∫ u in (0 : ℝ)..t, F.U s (F.U u x)) = _
  simp_rw [← F.add]
  rw [intervalIntegral.integral_comp_add_left (fun u => F.U u x), add_zero]
  exact (intervalIntegral.integral_interval_sub_left
    ((F.strong x).intervalIntegrable 0 (s + t)) ((F.strong x).intervalIntegrable 0 s)).symm

theorem primitive_deriv (x : E) (t : ℝ) :
    HasDerivAt (fun s => F.U s (primitive F x t)) (F.U t x - x) 0 := by
  simp_rw [slide]
  have h := ((fundamental F x (0 + t)).comp_add_const 0 t).sub (fundamental F x 0)
  simpa only [zero_add, F.zero, Pi.sub_def] using h

def test (x : E) (t : ℝ) : (generator F).domain :=
  ⟨primitive F x t, (primitive_deriv F x t).differentiableAt⟩

theorem generator_test (x : E) (t : ℝ) :
    generator F (test F x t) = I • (F.U t x - x) :=
  congrArg (I • ·) (primitive_deriv F x t).deriv

theorem dense : Dense ((generator F).domain : Set E) := by
  intro x
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (fundamental F x 0)
  rw [F.zero] at h
  apply mem_closure_of_tendsto h
  filter_upwards with t
  exact ((generator F).domain.restrictScalars ℝ).smul_mem _
    ((generator F).domain.sub_mem (test F x _).property (test F x _).property)

omit [CompleteSpace E] in
theorem move (x z : E) (t : ℝ) : ⟪x, F.U t z⟫_ℂ = ⟪F.U (-t) x, z⟫_ℂ := by
  rw [← (F.U (-t)).inner_map_map x, ← F.add, neg_add_cancel, F.zero]

theorem move_primitive (x z : E) (t : ℝ) :
    ⟪x, primitive F z (-t)⟫_ℂ = -⟪primitive F x t, z⟫_ℂ := by
  have aux (y w : E) (r : ℝ) :
      ⟪y, primitive F w r⟫_ℂ = ∫ s in (0 : ℝ)..r, ⟪y, F.U s w⟫_ℂ :=
    ((innerSL ℂ y).intervalIntegral_comp_comm ((F.strong w).intervalIntegrable _ _)).symm
  rw [aux]
  simp_rw [move F x z]
  rw [intervalIntegral.integral_comp_neg (fun s => ⟪F.U s x, z⟫_ℂ), neg_neg, neg_zero,
    intervalIntegral.integral_symm]
  congr 1
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, aux]
  have hc : Continuous (fun s => ⟪F.U s x, z⟫_ℂ) := (F.strong x).inner continuous_const
  rw [← show ∫ s in (0 : ℝ)..t, starRingEnd ℂ ⟪F.U s x, z⟫_ℂ =
      starRingEnd ℂ (∫ s in (0 : ℝ)..t, ⟪F.U s x, z⟫_ℂ) from
    Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp_rw [inner_conj_symm]

/-- Testing against integrated orbits recovers a vector identity for every
vector in the adjoint domain. No differentiability of its orbit is presumed. -/
theorem adjoint_integral (x : (generator F).adjoint.domain) (t : ℝ) :
    F.U t x.val = x.val + (-I) • primitive F ((generator F).adjoint x) t := by
  apply ext_inner_right ℂ
  intro z
  have h := LinearPMap.adjoint_isFormalAdjoint (dense F) x (test F z (-t))
  rw [generator_test, inner_smul_right, inner_sub_right, move, neg_neg] at h
  change ⟪_, primitive F z (-t)⟫_ℂ = _ at h
  rw [move_primitive] at h
  rw [inner_add_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  apply mul_left_cancel₀ I_ne_zero
  rw [mul_add, ← mul_assoc, I_mul_I]
  linear_combination -h

theorem adjoint_derivative (x : (generator F).adjoint.domain) :
    HasDerivAt (fun t => F.U t x.val) (-I • (generator F).adjoint x) 0 := by
  simp_rw [adjoint_integral F x]
  have h := ((fundamental F ((generator F).adjoint x) 0).const_smul (-I)).const_add x.val
  simpa only [F.zero, Pi.smul_def] using h

/-- Stone's self-adjointness theorem, including equality of domains. -/
theorem self_adjoint : IsSelfAdjoint (generator F) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((symmetric F).le_adjoint (dense F))
  refine And.intro (fun x hx => (adjoint_derivative F ⟨x, hx⟩).differentiableAt) ?_
  intro x y h
  have hd := adjoint_derivative F x
  rw [h] at hd
  exact smul_right_injective E (neg_ne_zero.mpr I_ne_zero) (hd.unique (at_zero F y))

/-- A self-adjoint operator has no proper symmetric extension. -/
theorem maximal {A B : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : B.IsFormalAdjoint B) (h : A ≤ B) : A = B := by
  apply le_antisymm h
  have aux : A.IsFormalAdjoint B := by
    intro x y
    let x' : B.domain := ⟨x.val, h.1 x.property⟩
    rw [show A x = B x' from h.2 rfl]
    exact hB x' y
  have le := aux.le_adjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at le

/-- Any self-adjoint operator giving the derivative on its own domain
coincides with the full generator. -/
theorem unique {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x : A.domain, HasDerivAt (fun t => F.U t x.val) (-I • A x) 0) :
    A = generator F := by
  apply maximal hA (symmetric F)
  refine And.intro (fun x hx => (h ⟨x, hx⟩).differentiableAt) ?_
  intro x y he
  have hd := h x
  rw [he] at hd
  exact smul_right_injective E (neg_ne_zero.mpr I_ne_zero) (hd.unique (at_zero F y))

omit [CompleteSpace E] in
theorem invariant (x : (generator F).domain) (t : ℝ) :
    F.U t x.val ∈ (generator F).domain := by
  have h := (schrodinger F x (0 + t)).comp_add_const 0 t
  change DifferentiableAt ℝ (fun s => F.U s (F.U t x.val)) 0
  simpa only [F.add] using h.differentiableAt

omit [CompleteSpace E] in
theorem commute (x : (generator F).domain) (t : ℝ) :
    generator F ⟨F.U t x.val, invariant F x t⟩ = F.U t (generator F x) := by
  have h := (schrodinger F x (0 + t)).comp_add_const 0 t
  simp only [zero_add, F.add] at h
  exact smul_right_injective E (neg_ne_zero.mpr I_ne_zero)
    ((at_zero F ⟨_, invariant F x t⟩).unique h)

omit [CompleteSpace E] in
/-- The Hamiltonian acts on the state at time t. -/
theorem equation (x : (generator F).domain) (t : ℝ) :
    I • deriv (fun s => F.U s x.val) t = generator F ⟨F.U t x.val, invariant F x t⟩ := by
  rw [commute, (schrodinger F x t).deriv, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

theorem stone :
    ∃! A : E →ₗ.[ℂ] E, IsSelfAdjoint A ∧
      (∀ x : A.domain, ∀ t, HasDerivAt (fun s => F.U s x.val) (-I • F.U t (A x)) t) ∧
      ∀ x t, x ∈ A.domain ↔ DifferentiableAt ℝ (fun s => F.U s x) t := by
  refine ⟨generator F, ⟨self_adjoint F, schrodinger F, domain_iff F⟩, ?_⟩
  intro A h
  exact unique F h.1 fun x => by simpa only [F.zero] using h.2.1 x 0

end
end Theory.Stone
