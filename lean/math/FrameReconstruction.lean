import math.FrameSymmetries
import math.QuantumTheory

/-!
# Finite quantum reconstruction on the space of frame laws

This gives the same conclusion type as the operational reconstruction
for a particular, mathematically defined family. The input coordinates
are the probabilities themselves. The changes are the surjective
processes of the convex sets. Tests are bounded affine questions.

All numbered physical predicates are absent. The choice of complex
frames is part of the object being classified.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateCount StateAutomorphisms StateEffects KadisonWigner
open ModelOperations QuantumTheory Submodule
open scoped ComplexOrder

abbrev Raw (n : ℕ) := ↥(span ℝ (laws (Fin n)))

theorem finite_span (n : ℕ) : FiniteDimensional ℝ (Raw n) := by
  unfold Raw
  rw [span_laws]
  exact Module.Finite.of_injective (LinearEquiv.ofInjective (record (Fin n))
    (faithful _)).symm.toLinearMap (LinearEquiv.injective _)

def system (n : ℕ) : System.{0} where
  V := Raw n
  fin := finite_span n
  states := {p | ∀ v, 0 ≤ p.val v}
  zero := fun _ => le_rfl
  plus h k v := add_nonneg (h v) (k v)
  scale h _ ht v := mul_nonneg ht (h v)

abbrev Space (n : ℕ) := (system n).Space
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The second span in `System.Space` discards no coordinates. -/
theorem full_span (n : ℕ) : span ℝ (system n).states = ⊤ := by
  apply top_unique
  intro p _
  let p' : Raw n := p
  have aux (q : ListSpace (Fin n)) (hq : q ∈ span ℝ (laws (Fin n))) :
      (⟨q,hq⟩ : Raw n) ∈ span ℝ (system n).states := by
    induction hq using Submodule.span_induction with
    | mem q hq => exact subset_span (show Law q from hq).nonneg
    | zero => exact zero_mem _
    | add _ _ _ _ h k => exact add_mem h k
    | smul a _ _ h => exact smul_mem _ a h
  exact aux p'.val p'.property

theorem system_count (n : ℕ) : (system n).count = n^2 :=
  (LinearEquiv.ofTop _ (full_span n)).finrank_eq.trans (count n)

def view (n : ℕ) : Space n →ₗ[ℝ] ListSpace (Fin n) :=
  (span ℝ (laws (Fin n))).subtype.comp (span ℝ (system n).states).subtype

theorem view_inj (n : ℕ) : Function.Injective (view n) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def includeLaw (n : ℕ) : ListSpace (Fin n) →ₗ[ℝ] Space n := (view n).leftInverse

theorem include_view (x : Space n) : includeLaw n (view n x) = x :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (view_inj n)) x

theorem view_include {p : ListSpace (Fin n)} (h : Law p) : view n (includeLaw n p) = p := by
  let q : Raw n := ⟨p,subset_span h⟩
  let x : Space n := ⟨q,subset_span h.nonneg⟩
  exact congrArg (view n) (include_view x)

/-- The numerical coordinate map on the weighted span. -/
def chart (n : ℕ) : Space n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := (decode _).comp (view n)

theorem chart_on {x : Space n} (hx : Law (view n x)) :
    chart n x ∈ densities (Fin n) ∧ table _ (chart n x) = view n x :=
  law_coordinates hx

theorem chart_full {X : M} (hx : X ∈ densities (Fin n)) :
    ∃ x : Space n, Law (view n x) ∧ chart n x = X := by
  refine ⟨includeLaw n (table _ X),?_,?_⟩
  · rw [view_include (table_law hx)]; exact table_law hx
  · rw [chart,LinearMap.comp_apply,view_include (table_law hx),decode_table hx.1.isHermitian]

/-- Allowed changes are defined before choosing a matrix representative. -/
def transformations (n : ℕ) : Submonoid (Module.End ℝ (Space n)) where
  carrier := {g | ∃ f, Reversible f ∧ ∀ x, Law (view n x) → view n (g x) = f (view n x)}
  one_mem' := ⟨id,reversible_id _,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    refine ⟨f ∘ g,reversible_comp hf hg,fun x hx => ?_⟩
    have h : Law (view n (b x)) := by rw [hb _ hx]; exact hg.1.1.maps _ hx
    exact (ha _ h).trans (congrArg f (hb _ hx))

def family : Family system := fun n => {
  states := {x | Law (view n x)}
  changes := transformations n
  effects := {g | Question (fun p => g (includeLaw n p))}
  valid := by
    intro g hg x hx
    have h := (show Question _ from hg).bounded (x := view n x) hx
    simpa only [include_view] using h
  onto := by
    rintro g ⟨f,hf,eq⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change Law (view n (g y))
      rw [eq _ hy]
      exact hf.1.1.maps _ hy
    · intro hx
      obtain ⟨p,hp,e⟩ := hf.2 (show Law (view n x) from hx)
      have h : Law (view n (includeLaw n p)) := by rw [view_include hp]; exact hp
      exact ⟨_,h,view_inj n ((eq _ h).trans ((congrArg f (view_include hp)).trans e))⟩ }

/-- Nonvacuity for every positive size. -/
theorem inhabited (n : ℕ) (hn : 1 ≤ n) : (family n).states.Nonempty := by
  have h : basisP (⟨0,hn⟩ : Fin n) ∈ densities (Fin n) := ketbra_mem (by simp)
  obtain ⟨x,hx,_⟩ := chart_full h
  exact ⟨x,hx⟩

theorem identify_states (n : ℕ) :
    Set.BijOn (chart n) (family n).states (densities (Fin n)) := by
  refine ⟨fun _ hx => (chart_on hx).1,?_,fun _ hx => chart_full hx⟩
  intro x hx y hy h
  exact view_inj n ((chart_on hx).2.symm.trans
    ((congrArg (table _) h).trans (chart_on hy).2))

theorem identify_changes {g} (hg : g ∈ (family n).changes) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ x ∈ (family n).states, chart n (g x) = conjN U (chart n x) := by
  obtain ⟨f,hf,e⟩ := hg
  obtain ⟨U,hu,ha⟩ := (reversible_iff f).mp hf
  refine ⟨U,hu,fun x hx => ?_⟩
  obtain ⟨hX,eq⟩ := chart_on hx
  change decode _ (view n (g x)) = _
  rw [e x hx,← eq,ha _ hX,decode_table (UnitaryActions.conj_mem hu hX).1.isHermitian]

theorem realize_unitary {U : M} (hu : Uᴴ * U = 1) :
    ∃ g ∈ (family n).changes, ∀ x ∈ (family n).states, chart n (g x) = conjN U (chart n x) := by
  let L := (table (Fin n)).comp ((conjN U).comp (decode (Fin n)))
  let g := (includeLaw n).comp (L.comp (view n))
  have hL : Reversible L := by
    refine (reversible_iff _).mpr ⟨U,hu,fun X hx => ?_⟩
    simp only [L,LinearMap.comp_apply,decode_table hx.1.isHermitian]
  have he (x : Space n) (hx : Law (view n x)) : view n (g x) = L (view n x) :=
    view_include (hL.1.1.maps _ hx)
  refine ⟨g,⟨L,hL,he⟩,fun x hx => ?_⟩
  change decode _ (view n (g x)) = _
  rw [he _ hx]
  exact decode_table (UnitaryActions.conj_mem hu (chart_on hx).1).1.isHermitian

theorem identify_tests {g} (hg : g ∈ (family n).effects) :
    ∃ E : M, Effect E ∧ ∀ x ∈ (family n).states, g x = odds E (chart n x) := by
  obtain ⟨E,⟨he,eq⟩,_⟩ := (question_iff (fun p => g (includeLaw n p))).mp hg
  refine ⟨E,he,fun x hx => ?_⟩
  simpa only [include_view,chart,LinearMap.comp_apply] using eq _ hx

theorem realize_test {E : M} (he : Effect E) :
    ∃ g ∈ (family n).effects, ∀ x ∈ (family n).states, g x = odds E (chart n x) := by
  let g := (odds E).comp (chart n)
  refine ⟨g,?_,fun _ _ => rfl⟩
  change Question (fun p => g (includeLaw n p))
  constructor
  · intro p hp
    have hx : Law (view n (includeLaw n p)) := by rw [view_include hp]; exact hp
    exact StateEffects.valid he (chart_on hx).1
  · intro p q _ _ a b _ _ _
    simp only [map_add,map_smul,smul_eq_mul]

theorem identifies (n : ℕ) : Identifies (family n) (chart n) :=
  ⟨identify_states n,fun _ hg => identify_changes hg,fun _ hu => realize_unitary hu,
    fun _ hg => identify_tests hg,fun _ he => realize_test he⟩

/-- A closed reconstruction theorem for the family of frame laws. -/
theorem finite_quantum_reconstruction :
    (system 2).count = 4 ∧ ∀ n, 1 ≤ n → Reconstructed family n :=
  ⟨(system_count 2).trans (by decide),fun n _ => ⟨_,identifies n⟩⟩

end
end Theory.FrameTheory
