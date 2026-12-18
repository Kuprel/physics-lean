import math.FrameProbability

/-!
# Geometry and binary questions in frame probabilities

Take the probability lists themselves as the points of the convex set.
The coordinate chart, dimension and extreme points follow from the
classification of these lists.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms Universal StateExtension Set Submodule
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

abbrev ListSpace (ι : Type) [Fintype ι] [DecidableEq ι] := Outcome ι → ℝ

def laws (ι : Type) [Fintype ι] [DecidableEq ι] : Set (ListSpace ι) := {p | Law p}

/-- The Hermitian space has no unobservable directions. -/
def record (ι : Type) [Fintype ι] [DecidableEq ι] :
    Herm ι →ₗ[ℝ] ListSpace ι := (table ι).comp (Herm ι).subtype

theorem faithful (ι : Type) [Fintype ι] [DecidableEq ι] : Function.Injective (record ι) :=
  fun x y eq => Subtype.ext (table_injective x.property y.property eq)

/-- A linear extension of the decoding map. Only the restriction to
the span of laws will be used. -/
def decode (ι : Type) [Fintype ι] [DecidableEq ι] : ListSpace ι →ₗ[ℝ] Matrix ι ι ℂ :=
  (Herm ι).subtype.comp (record ι).leftInverse

theorem decode_table {X : M} (h : X.IsHermitian) : decode ι (table ι X) = X :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (faithful ι)) (⟨X,h⟩ : Herm ι))

theorem law_coordinates {p : ListSpace ι} (h : Law p) :
    decode ι p ∈ densities ι ∧ table ι (decode ι p) = p := by
  obtain ⟨ρ,⟨hr,rfl⟩,_⟩ := (frame_iff p).mp h
  rw [decode_table hr.1.isHermitian]
  exact ⟨hr,rfl⟩

theorem state_bijection (ι : Type) [Fintype ι] [DecidableEq ι] :
    BijOn (decode ι) (laws ι) (densities ι) := by
  refine ⟨fun _ h => (law_coordinates h).1,?_,?_⟩
  · intro p hp q hq he
    exact (law_coordinates hp).2.symm.trans
      ((congrArg (table ι) he).trans (law_coordinates hq).2)
  · intro X hX
    exact ⟨table ι X,table_law hX,decode_table hX.1.isHermitian⟩

theorem convex (ι : Type) [Fintype ι] [DecidableEq ι] : Convex ℝ (laws ι) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hx,ex⟩ := law_coordinates hp
  obtain ⟨hy,ey⟩ := law_coordinates hq
  have h := table_law (convex_densities hx hy ha hb hab)
  rwa [map_add,map_smul,map_smul,ex,ey] at h

/-- A Hermitian argument is a difference of two nonnegative multiples of
densities. This form of span induction also works for complex-linear maps. -/
theorem on_hermitian {P : M → Prop} (zero : P 0)
    (density : ∀ X ∈ densities ι, P X)
    (scale : ∀ (a : ℝ) X, P X → P (a • X)) (sub : ∀ X Y, P X → P Y → P (X-Y))
    (X : M) (hX : X.IsHermitian) : P X := by
  have ray {A B : M} (h : Ray id A B) : P A := by
    rcases h with ⟨rfl,_⟩|⟨a,Y,_,hy,rfl,_⟩
    · exact zero
    · exact scale _ _ (density Y hy)
  obtain ⟨_,_,_,_,_,hx,hy,rfl,_⟩ := Diff.total id hX
  exact sub _ _ (ray hx) (ray hy)

theorem span_laws (ι : Type) [Fintype ι] [DecidableEq ι] :
    span ℝ (laws ι) = LinearMap.range (record ι) := by
  apply le_antisymm
  · apply span_le.mpr
    intro p hp
    obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
    exact ⟨⟨X,hx.1.isHermitian⟩,rfl⟩
  · rintro _ ⟨X,rfl⟩
    apply on_hermitian (P := fun Y => table ι Y ∈ span ℝ (laws ι)) _ _ _ _ X.val X.property
    · rw [map_zero]; exact zero_mem _
    · exact fun _ h => subset_span (table_law h)
    · intro a Y h; rw [map_smul]; exact smul_mem _ _ h
    · intro Y Z hy hz; rw [map_sub]; exact sub_mem hy hz

/-- Dimension is computed on the original lists, including their weights. -/
theorem count (n : ℕ) : Module.finrank ℝ (span ℝ (laws (Fin n))) = n^2 := by
  rw [span_laws,← (LinearEquiv.ofInjective (record (Fin n)) (faithful _)).finrank_eq]
  exact Composite.hermitian_count n

/-- An extreme list is exactly the list of a unit ray. -/
theorem pure (p : ListSpace ι) :
    p ∈ (laws ι).extremePoints ℝ ↔
      ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧ p = table ι (ketbra v v) := by
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨hx,eq⟩ := law_coordinates hp
    have ext : decode ι p ∈ (densities ι).extremePoints ℝ := by
      refine ⟨hx,?_⟩
      rintro X hX Y hY ⟨a,b,ha,hb,e,ab⟩
      have seg : p ∈ openSegment ℝ (table ι X) (table ι Y) := by
        refine ⟨a,b,ha,hb,e,?_⟩
        rw [← map_smul,← map_smul,← map_add,ab,eq]
      exact table_injective hX.1.isHermitian hx.1.isHermitian
        ((h (table_law hX) (table_law hY) seg).trans eq.symm)
    rw [extremePoints_densities] at ext
    obtain ⟨v,hv,he⟩ := ext
    exact ⟨v,hv,eq.symm.trans (congrArg (table ι) he)⟩
  · rintro ⟨v,hv,rfl⟩
    have hv' := ketbra_mem hv
    have ext : ketbra v v ∈ (densities ι).extremePoints ℝ := by
      rw [extremePoints_densities]
      exact ⟨v,hv,rfl⟩
    refine ⟨table_law hv',?_⟩
    rintro p hp q hq ⟨a,b,ha,hb,e,ab⟩
    obtain ⟨hx,ex⟩ := law_coordinates hp
    have seg : ketbra v v ∈ openSegment ℝ (decode ι p) (decode ι q) := by
      refine ⟨a,b,ha,hb,e,?_⟩
      rw [← map_smul,← map_smul,← map_add,ab,decode_table hv'.1.isHermitian]
    exact ex.symm.trans (congrArg (table ι) (ext.2 hx (law_coordinates hq).1 seg))

/-- No linear extension or effect is supplied with the binary question. -/
structure Question (f : ListSpace ι → ℝ) : Prop where
  bounded : MapsTo f (laws ι) (Icc (0:ℝ) 1)
  mix : ∀ p q, Law p → Law q → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    f (a • p + b • q) = a * f p + b * f q

theorem question_iff (f : ListSpace ι → ℝ) :
    Question f ↔ ∃! E : M, Effect E ∧ ∀ p, Law p → f p = odds E (decode ι p) := by
  constructor
  · intro h
    have hr : Reading (f ∘ table ι) := by
      refine ⟨fun X hx => h.bounded (table_law hx),?_⟩
      intro X Y hX hY a b ha hb e
      simp only [Function.comp_apply,map_add,map_smul]
      exact h.mix _ _ (table_law hX) (table_law hY) _ _ ha hb e
    obtain ⟨E,⟨he,agree⟩,unique⟩ := hr.represented
    refine ⟨E,⟨he,fun p hp => ?_⟩,?_⟩
    · obtain ⟨hx,eq⟩ := law_coordinates hp
      exact (congrArg f eq.symm).trans (agree _ hx)
    · rintro F ⟨hf,ha⟩
      refine unique F ⟨hf,fun X hx => ?_⟩
      rw [Function.comp_apply,ha _ (table_law hx),decode_table hx.1.isHermitian]
  · rintro ⟨E,⟨he,ha⟩,_⟩
    refine ⟨fun p hp => ?_,?_⟩
    · rw [ha _ hp]
      exact valid he (law_coordinates hp).1
    · intro p q hp hq a b h1 h2 h3
      rw [ha _ (convex ι hp hq h1 h2 h3),ha _ hp,ha _ hq]
      simp only [map_add,map_smul,smul_eq_mul]

end
end Theory.FrameTheory
