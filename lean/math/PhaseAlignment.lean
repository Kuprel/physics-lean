import math.PhaseSupport

/-!
# Identification of a full-support probability space

When two families of readings separate the respective points, equal
mixed moments force a unique homeomorphism matching all readings and
carrying one probability measure to the other.
-/
namespace Theory.PhaseMoments
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function

variable {X Y Z ι : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
  {v : C(X,Z)} {w : C(Y,Z)}

theorem align (a : expect μ v = expect ν w) (iv : Injective v) (iw : Injective w)
    (u : ∀ z, z ∈ range v ∨ z ∈ range w) :
    ∃ e : X ≃ₜ Y, MeasurePreserving e μ ν ∧ ∀ x, w (e x) = v x := by
  have l := image_subset a
  have r := image_subset a.symm
  have j : Surjective v := fun z => (u z).elim id (fun h => r h)
  have k : Surjective w := fun z => (u z).elim (fun h => l h) id
  let A : X ≃ₜ Z := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective v ⟨iv,j⟩) v.continuous
  let B : Y ≃ₜ Z := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective w ⟨iw,k⟩) w.continuous
  let e := A.trans B.symm
  have t : ∀ x, w (e x) = v x := fun x => B.apply_symm_apply (A x)
  refine ⟨e,⟨e.continuous.measurable,?_⟩,t⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map e.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have b := real_expect a (⟨fun z => f (B.symm z),
    f.continuous.comp B.symm.continuous⟩ : C(Z,ℝ))
  change (∫ x, f (e x) ∂μ) = ∫ y, f (B.symm (B y)) ∂ν at b
  simpa only [B.symm_apply_apply] using b

def Same (μ : Measure X) (ν : Measure Y) (f : X → ι → ℂ) (g : Y → ι → ℂ) :=
  ∀ n : ℕ, ∀ j : Fin n → ι, ∀ b : Fin n → Bool,
    (∫ x, ∏ i, if b i then star (f x (j i)) else f x (j i) ∂μ) =
      ∫ y, ∏ i, if b i then star (g y (j i)) else g y (j i) ∂ν

variable {f : X → ι → ℂ} {g : Y → ι → ℂ}

omit [T2Space Z] [CompactSpace Z] in
theorem evaluation (z : ι → C(Z,ℂ)) (p : List (ι × Bool)) (u : Z) :
    product z p u = ∏ i : Fin p.length, if (p.get i).2 then star (z (p.get i).1 u)
      else z (p.get i).1 u := by
  have h : (p.map (letter z)).prod = ∏ i : Fin p.length, letter z (p.get i) := by
    rw [← List.prod_ofFn]
    change _ = (List.ofFn (letter z ∘ p.get)).prod
    rw [← List.map_ofFn,List.ofFn_get]
  rw [product,h,ContinuousMap.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold letter
  split <;> rfl

theorem identify (cf : Continuous f) (cg : Continuous g) (fi : Injective f) (gi : Injective g)
    (h : Same μ ν f g) :
    ∃! e : X ≃ₜ Y, MeasurePreserving e μ ν ∧ ∀ x, g (e x) = f x := by
  let K := range f ∪ range g
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_range cf).union (isCompact_range cg))
  let P : C(X,K) := ⟨fun x => ⟨f x,Or.inl (mem_range_self x)⟩,cf.subtype_mk _⟩
  let Q : C(Y,K) := ⟨fun y => ⟨g y,Or.inr (mem_range_self y)⟩,cg.subtype_mk _⟩
  let z : ι → C(K,ℂ) := fun i =>
    ⟨fun u => u.val i,(continuous_apply i).comp continuous_subtype_val⟩
  have d : expect μ P = expect ν Q := by
    refine expectations z (fun x y k => Subtype.ext (funext k)) ?_
    intro p
    change (∫ x, product z p (P x) ∂μ) = ∫ y, product z p (Q y) ∂ν
    simp_rw [evaluation]
    exact h _ (fun i => (p.get i).1) (fun i => (p.get i).2)
  have u : ∀ r : K, r ∈ range P ∨ r ∈ range Q := by
    rintro ⟨r,⟨x,rfl⟩|⟨y,rfl⟩⟩
    · exact Or.inl ⟨x,rfl⟩
    exact Or.inr ⟨y,rfl⟩
  obtain ⟨e,m,r⟩ := align d (fun _ _ a => fi (congrArg Subtype.val a))
    (fun _ _ a => gi (congrArg Subtype.val a)) u
  have b : ∀ x, g (e x) = f x := fun x => congrArg Subtype.val (r x)
  refine ⟨e,⟨m,b⟩,fun e' a => ?_⟩
  exact Homeomorph.ext fun x => gi ((a.2 x).trans (b x).symm)

end
end Theory.PhaseMoments
