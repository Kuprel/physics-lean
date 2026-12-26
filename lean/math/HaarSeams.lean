import math.WilsonWalls

/-!
# Fixing independent links using endpoint symmetries

Splice two independent arrays along a set of coordinates. The result
has the original product Haar distribution. For an observable that
allows the removed coordinates to be absorbed by left and right
translations, one may first set all these coordinates to the identity.
-/
namespace Theory.HaarSeams
noncomputable section
set_option autoImplicit false
open Set MeasureTheory WilsonResampling
open scoped Classical

variable {I G : Type} [Group G] (A : Set I) (u v : I → G)

def splice (u v : I → G) : I → G := fun i => if i ∈ A then u i else v i

omit [Group G] in
theorem inside {i : I} (h : i ∈ A) : splice A u v i = u i := ite_eq_left h

omit [Group G] in
theorem outside {i : I} (h : i ∉ A) : splice A u v i = v i := ite_eq_right h

def join : ((I → G) × (I → G)) →* (I → G) where
  toFun p := splice A p.1 p.2
  map_one' := by ext i; simp [splice]
  map_mul' p q := by ext i; by_cases h : i ∈ A <;> simp [splice,h]

variable [TopologicalSpace G]

omit [Group G] in
theorem splice_cont : Continuous (fun p : (I → G) × (I → G) => splice A p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ A <;> simp only [splice,h,ite_true,ite_false] <;> fun_prop

variable [Fintype I] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem preserve : MeasurePreserving (join (G:=G) A) (μ.prod μ) μ := by
  have : (μ.prod μ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have s : Function.Surjective (join (G:=G) A) := by
    intro f
    exact ⟨(f,f),by ext i; simp [join,splice]⟩
  apply MonoidHom.measurePreserving (f := join (G:=G) A) (splice_cont A) s
  rw [measure_univ,measure_univ]

theorem integrate {F : (I → G) → ℝ} (h : Continuous F) :
    (∫ p, F (splice A p.1 p.2) ∂μ.prod μ) = ∫ x, F x ∂μ := by
  have e := integral_map (μ:=μ.prod μ) (preserve A μ).measurable.aemeasurable h.aestronglyMeasurable
  rw [(preserve A μ).map_eq] at e
  exact e.symm

theorem fix {F : (I → G) → ℝ} (h : Continuous F)
    (k : ∀ x : I → G, ∃ a b : I → G, ∀ y : I → G,
      F (splice A x y) = F (mask Aᶜ (a*y*b))) :
    (∫ x, F x ∂μ) = ∫ y, F (mask Aᶜ y) ∂μ := by
  have := WilsonLocal.haar_right μ
  rw [← integrate A μ h,integral_prod (fun p : (I → G) × (I → G) => F (splice A p.1 p.2))
    ((h.comp (splice_cont A)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have z (x : I → G) : (∫ y, F (splice A x y) ∂μ) = ∫ y, F (mask Aᶜ y) ∂μ := by
    obtain ⟨a,b,e⟩ := k x
    simp_rw [e]
    exact (integral_mul_left_eq_self (μ:=μ) (fun y => F (mask Aᶜ (y*b))) a).trans
      (integral_mul_right_eq_self (μ:=μ) (fun y => F (mask Aᶜ y)) b)
  simp only [z,integral_const,probReal_univ,one_smul]

theorem fold {F : (I → G) → ℝ} (h : Continuous F)
    {θ : (I → G) → I → G} (p : MeasurePreserving θ μ μ) :
    (∫ q, F (splice A q.1 (θ q.2)) ∂μ.prod μ) = ∫ x, F x ∂μ := by
  have d := (MeasurePreserving.id μ).prod p
  have e := integral_map (μ:=μ.prod μ) d.measurable.aemeasurable
    (h.comp (splice_cont A)).aestronglyMeasurable
  rw [d.map_eq] at e
  exact e.symm.trans (integrate A μ h)

end
end Theory.HaarSeams
