import physics.Axioms

/-! # Reading a complex number by two bounded real comparisons -/
namespace Theory.ActionReadings
open Set Axioms
noncomputable section

/-- The two descriptions use the same binary scale for either
quadrature. The scale need not be linear or shared across runs. -/
def same (x y : ℂ) : Prop :=
  ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ r, f r ∈ Icc (0:ℝ) 1) ∧
    A22 (fun (b : Bool) (_ : Unit) (i : Bool) =>
      let z := if b then x else y
      f (if i then z.re else z.im))

theorem equal {x y : ℂ} (h : same x y) : x = y := by
  obtain ⟨_,inj,_,lab⟩ := h
  exact Complex.ext (inj (lab true false () true)) (inj (lab true false () false))

/-- A fixed bounded injective meter witnesses every equality, so
the existential choice of a meter contributes no extra assumption. -/
theorem same_iff {x y : ℂ} : same x y ↔ x = y := by
  refine ⟨equal, ?_⟩
  rintro rfl
  exact ⟨Real.sigmoid,Real.sigmoid_injective,
    fun r => ⟨Real.sigmoid_nonneg r, Real.sigmoid_le_one r⟩,
    fun i j _ _ => by simp⟩

theorem compared_eq : same = (Eq : ℂ → ℂ → Prop) :=
  funext fun _ => funext fun _ => propext same_iff

end
end Theory.ActionReadings
