import FromAxioms.Apart

/-!
# From operational tests to conditioning and compactness

A complete list of inequalities characterizes the preparation cone.
This is stronger than being able to tell preparations apart. Complements
bound every test by the same total. In finite dimension the resulting
normalized base is compact. The joint cone only needs a closed description.
-/
namespace FromAxioms.TestCones
open StateCount Apart Products Set
noncomputable section

variable {A B P : StateCount.System}
abbrev Tests (A : StateCount.System) := Set (Module.Dual ℝ A.Space)

/-- A candidate weighted vector is available exactly when it passes
all the stated inequalities. -/
def Complete (E : Tests A) : Prop :=
  ∀ x, x ∈ A.cone ↔ ∀ e ∈ E, 0 ≤ e x

def Pointed (A : StateCount.System) : Prop :=
  ∀ x ∈ A.cone, -x ∈ A.cone → x = 0

structure TestsFor (A : StateCount.System) where
  tests : Tests A
  total : Module.Dual ℝ A.Space
  valid : ∀ e ∈ tests, ∀ x ∈ A.cone, 0 ≤ e x
  complement : ∀ e ∈ tests, total - e ∈ tests
  separates : Separates tests

theorem separates_of_complete {E : Tests A} (hc : Complete E) (hp : Pointed A) :
    Separates E := by
  intro x _ y _ he
  apply sub_eq_zero.mp
  apply hp
  · apply (hc _).mpr
    intro e h
    rw [map_sub,he e h,sub_self]
  · apply (hc _).mpr
    intro e h
    rw [map_neg,map_sub,he e h,sub_self,neg_zero]

def of_complete (E : Tests A) (u : Module.Dual ℝ A.Space) (hc : Complete E)
    (hp : Pointed A) (hn : ∀ e ∈ E, u - e ∈ E) : TestsFor A :=
  ⟨E,u,fun e he x hx => (hc x).mp hx e he,hn,separates_of_complete hc hp⟩

theorem closed_of_complete {E : Tests A} (hc : Complete E) : ClosedCone A := by
  let C := coords A.Space
  let f := fun e : Module.Dual ℝ A.Space => e ∘ₗ C.symm.toLinearMap
  have he : C '' A.cone = ⋂ e ∈ E, {x | 0 ≤ f e x} := by
    ext x
    rw [LinearEquiv.image_eq_preimage_symm,mem_preimage,hc,mem_iInter₂]
    rfl
  unfold ClosedCone
  rw [he]
  exact isClosed_biInter fun e _ => isClosed_le continuous_const
    (f e).continuous_of_finiteDimensional

namespace TestsFor
variable (D : TestsFor A)

theorem upper {e} (he : e ∈ D.tests) {x} (hx : x ∈ A.cone) : e x ≤ D.total x :=
  sub_nonneg.mp (D.valid _ (D.complement e he) x hx)

def weight : Weight A where
  total := D.total
  pos x hx hn := by
    by_contra! h
    apply hn
    apply D.separates x hx 0 A.zero
    intro e he
    rw [map_zero]
    exact (D.upper he hx |>.trans h).antisymm (D.valid e he x hx)

theorem bounded (g : Module.Dual ℝ A.Space) :
    ∃ M : ℝ, ∀ x ∈ base D.weight, |g x| ≤ M := by
  have hg : g ∈ Submodule.span ℝ D.tests := by rw [span_tests _ D.separates]; trivial
  induction hg using Submodule.span_induction with
  | mem e he =>
    refine ⟨1,fun x hx => ?_⟩
    rw [abs_of_nonneg (D.valid _ he x hx.1)]
    exact (D.upper he hx.1).trans_eq hx.2
  | zero => exact ⟨0,fun x _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,fun x hx => (abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩
  | smul r f _ hf =>
    obtain ⟨a,ha⟩ := hf
    refine ⟨|r| * a,fun x hx => ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha x hx) (abs_nonneg _)

theorem compact (hc : ClosedCone A) : CompactBase D.weight := by
  let C := coords A.Space
  let f := D.total ∘ₗ C.symm.toLinearMap
  have he : C '' base D.weight = (C '' A.cone) ∩ {x | f x = 1} := by
    ext x
    rw [LinearEquiv.image_eq_preimage_symm,mem_inter_iff,LinearEquiv.image_eq_preimage_symm]
    rfl
  have hcl : IsClosed (C '' base D.weight) := by
    rw [he]
    exact hc.inter (isClosed_eq f.continuous_of_finiteDimensional continuous_const)
  choose M hM using fun i => D.bounded (LinearMap.proj i ∘ₗ C.toLinearMap)
  refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset hcl ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => (abs_le.mp (hM i x hx)).1, fun i => (abs_le.mp (hM i x hx)).2⟩

/-- The weighted form of allowing all bounded tests on a system. -/
def Unrestricted : Prop :=
  ∀ e : Module.Dual ℝ A.Space, (∀ x ∈ A.cone, 0 ≤ e x ∧ e x ≤ D.total x) → e ∈ D.tests

/-- With all bounded tests the only gap between the preparation cone
and the inequalities read in the lab is closedness. A separating
functional can be rescaled to an allowed test. -/
theorem complete_iff_closed (hu : D.Unrestricted) : Complete D.tests ↔ ClosedCone A := by
  refine ⟨closed_of_complete,fun hc x => ⟨fun hx e he => D.valid e he x hx,?_⟩⟩
  intro h
  by_contra hn
  let C := coords A.Space
  have hconv : Convex ℝ A.cone :=
    fun _ ha _ hb r s hr hs _ => A.plus (A.scale ha r hr) (A.scale hb s hs)
  have hout : C x ∉ C '' A.cone := fun hx => hn (C.injective.mem_set_image.mp hx)
  obtain ⟨f,t,hx,ht⟩ := geometric_hahn_banach_point_closed
    (hconv.linear_image C.toLinearMap) hc hout
  let g := f.toLinearMap ∘ₗ C.toLinearMap
  have hl (y) (hy : y ∈ A.cone) : t < g y := ht _ ⟨y,hy,rfl⟩
  have ht0 : t < 0 := by simpa using hl 0 A.zero
  have hg (y) (hy : y ∈ A.cone) : 0 ≤ g y := by
    by_contra! hneg
    have h' := hl ((t / g y) • y) (A.scale hy _ (div_nonneg_of_nonpos ht0.le hneg.le))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at h'
    exact lt_irrefl _ h'
  obtain ⟨M,hM⟩ := D.bounded g
  let b := |M| + 1
  have hb : 0 < b := by unfold b; positivity
  have hm : b⁻¹ • g ∈ D.tests := by
    apply hu
    intro y hy
    rw [LinearMap.smul_apply,smul_eq_mul]
    refine ⟨mul_nonneg (inv_pos.mpr hb).le (hg _ hy),?_⟩
    rw [inv_mul_le_iff₀ hb]
    by_cases h0 : y = 0
    · simp [h0]
    obtain ⟨a,ha,he⟩ := normalize D.weight hy h0
    have hga : g a ≤ b := (le_abs_self _).trans ((hM _ ha).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
    conv_lhs => rw [he,map_smul,smul_eq_mul]
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left hga (D.weight.pos y hy h0).le
  have hbad : g x < 0 := hx.trans ht0
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hb) hbad).not_ge (h _ hm)

end TestsFor

/-- Only directly attainable joint test probabilities occur here. -/
def Odds (T : LocalTomography A B P) (E : Tests A) (F : Tests B) : Prop :=
  ∀ z ∈ P.cone, ∀ e ∈ E, ∀ f ∈ F, 0 ≤ f (slice (T.table z) e)

variable (T : LocalTomography A B P) (D : TestsFor A) (R : TestsFor B)

theorem conditioning (hc : Complete R.tests) (ho : Odds T D.tests R.tests) :
    Conditions T D.weight D.tests := by
  intro z hz e he
  exact ⟨(hc _).mpr (ho z hz e he), (hc _).mpr (ho z hz _ (D.complement e he))⟩

theorem conditioning_iff (hc : Complete R.tests) :
    Conditions T D.weight D.tests ↔ Odds T D.tests R.tests :=
  ⟨fun h z hz e he _ hf => R.valid _ hf _ (h z hz e he).1,conditioning T D R hc⟩

def setup {J : Tests P} (hc : Complete R.tests) (hj : Complete J)
    (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests (base D.weight) (base R.weight)) :
    Setup T :=
  ⟨D.weight,R.weight,D.tests,D.separates,conditioning T D R hc ho,
    R.compact (closed_of_complete hc),closed_of_complete hj,labs⟩

theorem products {I J : Type*} (hc : Complete R.tests) (hp : ClosedCone P)
    (ho : Odds T D.tests R.tests) (labs : SeparateLabs T D.weight R.weight D.tests I J) :
    ProductPreparations T :=
  products_of_separate_labs T _ _ _ D.separates (conditioning T D R hc ho)
    (R.compact (closed_of_complete hc)) hp labs

end
end FromAxioms.TestCones
