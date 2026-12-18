import math.CalibratedTables

/-!
# Regrouping a two-outcome record

On spanning preparations, grouping every subset of the two labels
recovers the total and the complement as actual linear functionals.
The zero event is included as a degenerate record so this also handles
a possibly empty initial menu. Conditioning a bilinear record on its
second outcome is then just conditioning on the complemented event.
-/

namespace Theory.BinaryRecords
open Set
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A diagonal table with real entries for yes and no. -/
def table (u e : Module.Dual ℝ V) : V →ₗ[ℝ] Matrix Bool Bool ℂ where
  toFun x := Matrix.diagonal fun i => if i then (e x : ℂ) else ((u x - e x : ℝ) : ℂ)
  map_add' x y := by
    ext i j
    by_cases h : i = j
    · subst j
      cases i <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ h]
  map_smul' a x := by
    ext i j
    by_cases h : i = j
    · subst j
      cases i <;> simp [Complex.real_smul] <;> ring
    · simp [Matrix.diagonal_apply_ne _ h]

theorem sum_table (u e : Module.Dual ℝ V) (p : Bool → ℝ) (x : V) :
    (∑ i, p i * (table u e x i i).re) = p true * e x + p false * (u x - e x) := by
  simp [table,Fintype.sum_bool]

theorem regroup (E : Set (Module.Dual ℝ V)) (S : Set V) (u : Module.Dual ℝ V)
    (spans : Submodule.span ℝ S = ⊤) :
    (∀ e ∈ insert (0 : Module.Dual ℝ V) E, ∀ p : Bool → ℝ,
      (∀ i, p i = 0 ∨ p i = 1) →
        ∃ f ∈ E, ∀ x ∈ S, f x = ∑ i, p i * (table u e x i i).re) ↔
      u ∈ E ∧ ∀ e ∈ E, u - e ∈ E := by
  simp only [sum_table]
  constructor
  · intro group
    have comp (e) (he : e ∈ insert (0 : Module.Dual ℝ V) E) : u - e ∈ E := by
      obtain ⟨f,hf,read⟩ := group e he (fun i => if i then 0 else 1) (by intro i; cases i <;> simp)
      have eq : f = u - e := LinearMap.ext_on spans fun x hx => by simpa using read x hx
      exact eq ▸ hf
    exact ⟨by simpa using comp _ (mem_insert _ _), fun _ h => comp _ (mem_insert_of_mem _ h)⟩
  · rintro ⟨hu,comp⟩ e he p binary
    have zero : (0 : Module.Dual ℝ V) ∈ E := by simpa using comp u hu
    have yes : e ∈ E := (mem_insert_iff.mp he).elim (fun h => h.symm ▸ zero) id
    rcases binary true with h|h <;> rcases binary false with k|k
    · exact ⟨0,zero,fun x _ => by simp [h,k]⟩
    · exact ⟨_,comp e yes,fun x _ => by simp [h,k]⟩
    · exact ⟨e,yes,fun x _ => by simp [h,k]⟩
    · exact ⟨u,hu,fun x _ => by simp [h,k]⟩

end
end Theory.BinaryRecords

namespace Theory.FiniteData.Trial
noncomputable section
open Set StateCount QuantumTheory Products

variable {F : ℕ → StateCount.System.{0}} {O : Family F} {d : FiniteData F} {a b : ℕ}
  (t : Trial O d a b)

/-- Both entries of the complemented row are determined by the original
row and its marginal. There is no separate trial for the other outcome. -/
theorem complement_row (hu : d.total a ∈ (O a).effects)
    (one : ∀ x ∈ (O a).states, d.total a x = 1)
    (z : (O (a*b)).states) (e : (O a).effects) (hn : d.total a - e.val ∈ (O a).effects) :
    let n : (O a).effects := ⟨_,hn⟩
    t.E.read (t.E.left z) n = 1 - t.E.read (t.E.left z) e ∧
    ∀ f, t.E.both z n f = t.E.bit (t.E.right z) f - t.E.both z e f := by
  dsimp only
  constructor
  · rw [t.first,t.first]
    exact (LinearMap.sub_apply _ _ _).trans (congrArg (· - _) (one _ (t.E.left z).property))
  · intro f
    let u : (O a).effects := ⟨_,hu⟩
    have certain : t.E.read (t.E.left z) u = 1 :=
      (t.first _ u).trans (one _ (t.E.left z).property)
    rw [← t.E.certain_left z certain f,t.joint,t.joint,t.joint]
    change f.val (slice _ (d.total a - e.val)) = _
    rw [map_sub,map_sub]

end
end Theory.FiniteData.Trial
