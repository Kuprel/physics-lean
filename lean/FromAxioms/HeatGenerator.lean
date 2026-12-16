import FromAxioms.EuclideanGap

/-!
# The Hamiltonian of a symmetric strongly continuous heat semigroup

The strong right derivative defines the full generator domain. Interval
averages give a dense set in that domain. Testing the adjoint against
these averages identifies the two domains, without assuming any
differentiability of arbitrary orbits or boundedness of the generator.
-/
namespace FromAxioms.HeatGenerator
open Filter Topology MeasureTheory Complex
open scoped InnerProductSpace
noncomputable section

structure Flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  T : ℝ → E →L[ℂ] E
  zero : ∀ x, T 0 x = x
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, T (s+t) x = T s (T t x)
  symm : ∀ s x y, ⟪T s x,y⟫_ℂ = ⟪x,T s y⟫_ℂ
  strong : ∀ x, Continuous (fun s => T s x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Flow E)

abbrev halfLine := Set.Ici (0:ℝ)

theorem unique : UniqueDiffWithinAt ℝ halfLine 0 := uniqueDiffWithinAt_Ici _

def domain : Submodule ℂ E where
  carrier := {x | DifferentiableWithinAt ℝ (fun t => F.T t x) halfLine 0}
  zero_mem' := by
    change DifferentiableWithinAt ℝ (fun s => F.T s 0) halfLine 0
    simp only [map_zero]; exact differentiableWithinAt_const _
  add_mem' {x y} hx hy := by
    change DifferentiableWithinAt ℝ (fun t => F.T t x) halfLine 0 at hx
    change DifferentiableWithinAt ℝ (fun t => F.T t y) halfLine 0 at hy
    change DifferentiableWithinAt ℝ (fun s => F.T s (x+y)) halfLine 0
    simpa only [map_add,Pi.add_def] using hx.add hy
  smul_mem' c x hx := by
    change DifferentiableWithinAt ℝ (fun t => F.T t x) halfLine 0 at hx
    change DifferentiableWithinAt ℝ (fun s => F.T s (c • x)) halfLine 0
    simpa only [map_smul,Pi.smul_def] using
      (hx.hasDerivWithinAt.const_smul c).differentiableWithinAt

theorem velocity (x : domain F) :
    HasDerivWithinAt (fun t => F.T t x.val)
      (derivWithin (fun t => F.T t x.val) halfLine 0) halfLine 0 :=
  DifferentiableWithinAt.hasDerivWithinAt x.property

def H : E →ₗ.[ℂ] E where
  domain := domain F
  toFun :=
    { toFun := fun x => -derivWithin (fun t => F.T t x.val) halfLine 0
      map_add' := by
        intro x y
        simp only [Submodule.coe_add,map_add,← neg_add]
        exact congrArg Neg.neg (((velocity F x).add (velocity F y)).derivWithin unique)
      map_smul' := by
        intro c x
        simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply,smul_neg]
        exact congrArg Neg.neg (((velocity F x).const_smul c).derivWithin unique) }

theorem derivative (x : (H F).domain) :
    HasDerivWithinAt (fun t => F.T t x.val) (-H F x) halfLine 0 := by
  change HasDerivWithinAt _ (- -derivWithin (fun t => F.T t x.val) halfLine 0) _ _
  rw [neg_neg]
  exact velocity F x

def heat : EuclideanDecay.Heat (H F) where
  T := F.T
  zero := F.zero
  add := F.add
  symmetry := fun s _ => F.symm s
  velocity := derivative F

theorem symmetric : (H F).IsFormalAdjoint (H F) := by
  intro x y
  have a := (derivative F x).inner ℂ (hasDerivWithinAt_const (0:ℝ) halfLine y.val)
  have b := (hasDerivWithinAt_const (0:ℝ) halfLine x.val).inner ℂ (derivative F y)
  simp only [F.symm,F.zero,inner_zero_left,inner_zero_right,add_zero,zero_add,
    inner_neg_left,inner_neg_right] at a b
  exact neg_injective ((a.derivWithin unique).symm.trans (b.derivWithin unique))

variable [CompleteSpace E]
def primitive (x : E) (t : ℝ) := ∫ s in (0:ℝ)..t, F.T s x

theorem fundamental (x : E) (t : ℝ) :
    HasDerivAt (primitive F x) (F.T t x) t :=
  intervalIntegral.integral_hasDerivAt_right ((F.strong x).intervalIntegrable _ _)
    ((F.strong x).stronglyMeasurableAtFilter _ _) (F.strong x).continuousAt

theorem slide (x : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F.T s (primitive F x t) = primitive F x (s+t) - primitive F x s := by
  unfold primitive
  rw [← (F.T s).intervalIntegral_comp_comm ((F.strong x).intervalIntegrable _ _)]
  have k : (∫ u in (0:ℝ)..t, F.T s (F.T u x)) = ∫ u in (0:ℝ)..t, F.T (s+u) x := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact (F.add _ _ hs hu.1 x).symm
  rw [k,intervalIntegral.integral_comp_add_left (fun u => F.T u x),add_zero]
  exact (intervalIntegral.integral_interval_sub_left
    ((F.strong x).intervalIntegrable 0 (s+t)) ((F.strong x).intervalIntegrable 0 s)).symm

theorem primitive_deriv (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => F.T s (primitive F x t)) (F.T t x-x) halfLine 0 := by
  have h := ((fundamental F x (0+t)).comp_add_const 0 t).sub (fundamental F x 0)
  simp only [zero_add,F.zero,Pi.sub_def] at h
  exact h.hasDerivWithinAt.congr (fun _ hs => slide F x hs ht) (slide F x le_rfl ht)

def test (x : E) {t : ℝ} (ht : 0 ≤ t) : (H F).domain :=
  ⟨primitive F x t,(primitive_deriv F x ht).differentiableWithinAt⟩

theorem H_test (x : E) {t : ℝ} (ht : 0 ≤ t) : H F (test F x ht) = -(F.T t x - x) :=
  congrArg Neg.neg ((primitive_deriv F x ht).derivWithin unique)

theorem dense : Dense ((H F).domain : Set E) := by
  intro x
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (fundamental F x 0)
  rw [F.zero] at h
  apply mem_closure_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((H F).domain.restrictScalars ℝ).smul_mem _
    ((H F).domain.sub_mem (test F x (show 0 ≤ 0+t by simpa using (le_of_lt ht))).property
      (test F x le_rfl).property)

theorem move (x z : E) (t : ℝ) :
    ⟪x,primitive F z t⟫_ℂ = ⟪primitive F x t,z⟫_ℂ := by
  have aux (y w : E) : ⟪y,primitive F w t⟫_ℂ = ∫ s in (0:ℝ)..t, ⟪y,F.T s w⟫_ℂ :=
    ((innerSL ℂ y).intervalIntegral_comp_comm ((F.strong w).intervalIntegrable _ _)).symm
  rw [aux]
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm,aux]
  have hc : Continuous (fun s => ⟪x,F.T s z⟫_ℂ) := continuous_const.inner (F.strong z)
  rw [← show ∫ s in (0:ℝ)..t, starRingEnd ℂ ⟪x,F.T s z⟫_ℂ =
      starRingEnd ℂ (∫ s in (0:ℝ)..t, ⟪x,F.T s z⟫_ℂ) from
    Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp_rw [inner_conj_symm,F.symm]

theorem adjoint_integral (x : (H F).adjoint.domain) {t : ℝ} (ht : 0 ≤ t) :
    F.T t x.val = x.val - primitive F ((H F).adjoint x) t := by
  apply ext_inner_right ℂ
  intro z
  have h := LinearPMap.adjoint_isFormalAdjoint (dense F) x (test F z ht)
  rw [H_test,inner_neg_right,inner_sub_right] at h
  change ⟪_,primitive F z t⟫_ℂ = _ at h
  rw [move] at h
  rw [F.symm,inner_sub_left,h]
  abel

theorem adjoint_derivative (x : (H F).adjoint.domain) :
    HasDerivWithinAt (fun t => F.T t x.val) (-(H F).adjoint x) halfLine 0 := by
  have h := (fundamental F ((H F).adjoint x) 0).const_sub x.val
  rw [F.zero] at h
  exact h.hasDerivWithinAt.congr (fun _ ht => adjoint_integral F x ht) (adjoint_integral F x le_rfl)

theorem self_adjoint : IsSelfAdjoint (H F) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((symmetric F).le_adjoint (dense F))
  refine And.intro (fun x hx => (adjoint_derivative F ⟨x,hx⟩).differentiableWithinAt) ?_
  intro x y h
  have hd := adjoint_derivative F x
  rw [h] at hd
  exact neg_injective ((hd.derivWithin unique).symm.trans ((derivative F y).derivWithin unique))

omit [CompleteSpace E] in
theorem invariant {Ω : E} (h : ∀ t, F.T t Ω = Ω) : (Ω,0) ∈ (H F).graph := by
  have a : HasDerivWithinAt (fun t => F.T t Ω) 0 halfLine 0 := by
    simp_rw [h]
    exact hasDerivWithinAt_const _ _ _
  refine (H F).mem_graph_iff.mpr ⟨⟨Ω,a.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (a.derivWithin unique)).trans neg_zero

def Away (Ω : E) : Set E := {x | ⟪Ω,x⟫_ℂ = 0}

omit [CompleteSpace E] in
theorem full (Ω : E) : EuclideanDecay.denseAway Ω (Away Ω) :=
  ⟨fun _ h => h,fun _ h => subset_closure h⟩

/-- The gap excludes continuous spectrum too. The proof takes place
on the full graph domain of the generator. -/
theorem gap {Ω : E} {d : ℝ} (n : ‖Ω‖ = 1) (v : ∀ t, F.T t Ω = Ω)
    (b : ∀ x, ⟪Ω,x⟫_ℂ = 0 → ∀ t, 0 ≤ t → ‖F.T t x‖ ≤ Real.exp (-d*t)*‖x‖) :
    (Ω,0) ∈ (H F).graph ∧
    (∀ x y : E, (x,y) ∈ (H F).graph → ⟪Ω,x⟫_ℂ = 0 → d*‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
    (∀ r ∈ Set.Ioo 0 d, (r:ℂ) ∉ EuclideanGap.spectrum (H F)) := by
  have e := invariant F v
  have a : EuclideanDecay.decays (heat F) (Away Ω) d := by
    intro x hx
    refine ⟨‖x‖^2,fun s hs => ?_⟩
    change (⟪x,F.T s x⟫_ℂ).re ≤ _
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (b x hx s hs) (norm_nonneg _)).trans_eq (by ring)
  exact ⟨e,fun _ _ k => EuclideanDecay.form_bound (heat F) (full Ω) a k,
    fun _ hr => EuclideanGap.gap (heat F) (self_adjoint F) n e (full Ω) a hr⟩

end
end FromAxioms.HeatGenerator
