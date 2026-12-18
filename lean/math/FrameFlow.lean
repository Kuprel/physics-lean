import math.FrameReconstruction

/-!
# Real actions on frame probabilities

An individual affine symmetry can reverse the order of multiplication.
A real action has a half-step for every step, so this ambiguity disappears
without any assumptions on composition with other systems or on continuity.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateEffects KadisonWigner UnitaryActions
open Submodule ModelOperations
open scoped ComplexOrder

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Composing any onto affine map with itself removes the transpose. -/
theorem square {f : ListSpace ι → ListSpace ι}
    (hf : AffineOnLaws f) (onto : Set.SurjOn f (laws ι) (laws ι)) :
    Reversible (f ∘ f) := by
  obtain ⟨Φ,hp,_,ha⟩ := hf.linear
  have e : ⇑(Φ.restrictScalars ℝ) '' densities ι = densities ι := by
    apply Set.Subset.antisymm
    · rintro _ ⟨X,hX,rfl⟩; exact hp _ hX
    intro Y hy
    obtain ⟨p,hp',he⟩ := onto (table_law hy)
    obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp'
    exact ⟨X,hx,table_injective (hp X hx).1.isHermitian hy.1.isHermitian
      ((ha X hx).symm.trans he)⟩
  obtain ⟨U,hu,h|h⟩ := eq_conj_or_conj_transpose _ e
  · have rev : Reversible f := (reversible_iff f).mpr
      ⟨U,hu,fun X hx => (ha _ hx).trans (congrArg _ (h _ hx.1.isHermitian))⟩
    exact reversible_comp rev rev
  · have anti (X : M) (hx : X ∈ densities ι) : Φ X = U * Xᵀ * Uᴴ :=
      h _ hx.1.isHermitian
    have adj : Uᴴᵀᴴ = Uᵀ := by ext; simp
    have hv : Uᴴᵀᴴ * Uᴴᵀ = 1 := by rw [adj,← transpose_mul,hu,transpose_one]
    refine (reversible_iff _).mpr ⟨_,unitary_mul hu hv,fun X hx => ?_⟩
    rw [Function.comp_apply,ha _ hx,ha _ (hp _ hx),anti _ (hp _ hx),anti _ hx,conjN_mul]
    simp only [conjN_apply,transpose_mul,transpose_transpose,adj,mul_assoc]

/-- A group action on the convex set alone. -/
structure Motion (f : ℝ → ListSpace ι → ListSpace ι) : Prop where
  affine : ∀ t, AffineOnLaws (f t)
  zero : ∀ p, Law p → f 0 p = p
  add : ∀ s t p, Law p → f (s + t) p = f s (f t p)

theorem Motion.reversible {f : ℝ → ListSpace ι → ListSpace ι} (h : Motion f) (t : ℝ) :
    Reversible (f t) := by
  have onto (u : ℝ) : Set.SurjOn (f u) (laws ι) (laws ι) := by
    intro p hp
    refine ⟨_,(h.affine (-u)).maps p hp,?_⟩
    rw [← h.add _ _ _ hp,add_neg_cancel,h.zero _ hp]
  obtain ⟨U,hu,a⟩ := (reversible_iff _).mp (square (h.affine (t/2)) (onto _))
  refine (reversible_iff _).mpr ⟨U,hu,fun X hx => ?_⟩
  have m := h.add (t/2) (t/2) _ (table_law hx)
  rw [add_halves] at m
  exact m.trans (a _ hx)

end

/-- Every vector in the span is determined by normalized lists. -/
theorem laws_span (n : ℕ) : span ℝ (family n).states = ⊤ := by
  apply top_unique
  intro x _
  rw [← include_view x]
  have hx : view n x ∈ span ℝ (laws (Fin n)) := x.val.property
  generalize view n x = p at hx ⊢
  induction hx using span_induction with
  | mem p hp =>
    apply subset_span
    change Law (view n (includeLaw n p))
    rw [view_include hp]; exact hp
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ h k => rw [map_add]; exact add_mem h k
  | smul a p _ h => rw [map_smul]; exact smul_mem _ a h

def evaluate (n : ℕ) (v : Outcome (Fin n)) : Module.Dual ℝ (Space n) :=
  (LinearMap.proj v).comp (view n)

theorem evaluate_mem (n : ℕ) (v : Outcome (Fin n)) : evaluate n v ∈ (family n).effects := by
  change Question (fun p => evaluate n v (includeLaw n p))
  constructor
  · intro p hp
    change view n (includeLaw n p) v ∈ _
    rw [view_include hp,← (law_coordinates hp).2]
    exact StateEffects.valid v.property (law_coordinates hp).1
  · intro p q _ _ a b _ _ _
    simp only [map_add,map_smul,smul_eq_mul]

theorem evaluations_span (n : ℕ) : span ℝ (Set.range (evaluate n)) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ (Space n)).surjective φ
  have hz : x = 0 := by
    apply view_inj n
    rw [map_zero]
    exact funext fun v => (Submodule.mem_dualAnnihilator _).mp hφ (evaluate n v)
      (subset_span (Set.mem_range_self _))
  rw [hz,map_zero]

theorem questions_span (n : ℕ) : span ℝ (family n).effects = ⊤ := by
  apply top_unique
  rw [← evaluations_span n]
  exact span_mono (by rintro _ ⟨v,rfl⟩; exact evaluate_mem _ v)

variable {n : ℕ} {f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}

/-- Realize the motion by a group of linear maps on the full span. -/
theorem Motion.linear (h : Motion f) :
    ∃ g : ℝ → (family n).changesˣ, (∀ s t, g (s+t) = g s * g t) ∧
      ∀ t, ∀ x ∈ (family n).states, view n ((g t).val.val x) = f t (view n x) := by
  have oneStep (t : ℝ) : ∃ a : (family n).changes, ∀ x ∈ (family n).states,
      view n (a.val x) = f t (view n x) := by
    obtain ⟨U,hu,e⟩ := (reversible_iff _).mp (h.reversible t)
    obtain ⟨a,ha,ha'⟩ := realize_unitary hu
    refine ⟨⟨a,ha⟩,fun x hx => ?_⟩
    obtain ⟨hX,eq⟩ := chart_on hx
    rw [← (chart_on (moves _ ha hx)).2,ha' _ hx,← e _ hX,eq]
  choose a ha using oneStep
  have z : a 0 = 1 := by
    apply Subtype.ext
    apply LinearMap.ext_on (laws_span n)
    intro x hx
    exact view_inj n ((ha _ x hx).trans (h.zero _ hx))
  have mul (s t) : a (s+t) = a s * a t := by
    apply Subtype.ext
    apply LinearMap.ext_on (laws_span n)
    intro x hx
    apply view_inj n
    change view n ((a (s+t)).val x) = view n ((a s).val ((a t).val x))
    rw [ha _ _ hx,h.add _ _ _ hx,ha _ _ (moves _ (a t).property hx),ha _ _ hx]
  refine ⟨fun t => ⟨a t,a (-t),?_,?_⟩,fun s t => Units.ext (mul s t),ha⟩
  · rw [← mul,add_neg_cancel,z]
  · rw [← mul,neg_add_cancel,z]

end
end Theory.FrameTheory
