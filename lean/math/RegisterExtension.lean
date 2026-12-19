import math.MatrixIdle
import math.MatrixLabs
import math.WeightedReachability

/-!
# Which changes extend over an idle qubit?

On the standard quantum systems, form the largest monoid of changes
admitting an extension with one spectator. The two changes must each
map the full set of density matrices onto itself. Both may initially be
arbitrary real linear maps on the Hermitian span.
-/
namespace Theory.RegisterExtension
noncomputable section
open Matrix QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample StateAutomorphisms ModelOperations ManyTables
open ManyBits ManyBitPauli KadisonWigner LocalExperiments UnitaryActions
open scoped TensorProduct ComplexOrder Kronecker

theorem size_inj : Function.Injective size :=
  fun _ _ h => Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) h)

variable {n : ℕ}

/-- Every linear transformation mapping density matrices onto themselves. -/
def unrestricted (k : ℕ) : Operations (Space k) where
  states := (family k).states
  effects := (family k).effects
  valid := (family k).valid
  changes := {
    carrier := {g | ⇑g '' (family k).states = (family k).states}
    one_mem' := Set.image_id _
    mul_mem' := by
      intro g f hg hf
      change (⇑g ∘ ⇑f) '' _ = _
      rw [Set.image_comp,hf,hg] }
  onto := fun _ h => h

/-- Require just one tensor extension into the unrestricted larger system. -/
def extendable (n : ℕ) : Operations (Space (size n)) where
  states := (family (size n)).states
  effects := (family (size n)).effects
  valid := (family (size n)).valid
  changes := {
    carrier := {g | g ∈ (unrestricted (size n)).changes ∧
      ∃ f ∈ (unrestricted (size (n+1))).changes, ∀ z,
        (lastTable model.tables n).table (f z) =
          TensorProduct.map g LinearMap.id ((lastTable model.tables n).table z)}
    one_mem' := by
      refine ⟨(unrestricted _).changes.one_mem,1,(unrestricted _).changes.one_mem,fun z => ?_⟩
      change _ = TensorProduct.map LinearMap.id LinearMap.id _
      rw [TensorProduct.map_id]
      rfl
    mul_mem' := by
      rintro g h ⟨hg,f,hf,e⟩ ⟨hh,k,hk,d⟩
      refine ⟨(unrestricted _).changes.mul_mem hg hh,f * k,
        (unrestricted _).changes.mul_mem hf hk,fun z => ?_⟩
      rw [Module.End.mul_apply,e,d,← LinearMap.comp_apply,← TensorProduct.map_comp]
      rfl }
  onto := fun _ h => h.1

theorem unitary_extends (n : ℕ) : (family (size n)).changes ≤ (extendable n).changes := by
  intro g hg
  obtain ⟨f,hf,h⟩ := DeviceExample.idle n g hg
  exact ⟨(family _).onto g hg,f,(family _).onto f hf,h⟩

theorem states_span (k : ℕ) : Submodule.span ℝ (family k).states = ⊤ := by
  rw [← MatrixLabs.normalized]
  exact WeightedReachability.base_spans _

/-- One idle qubit rules out every extra change, even if the original
laboratory has no other controls. -/
theorem extendable_eq (n : ℕ) : (extendable n).changes = (family (size n)).changes := by
  refine le_antisymm ?_ (unitary_extends n)
  have states : ⇑(matrix model.tables sites n) '' (extendable n).states =
      densities (Bits (n+1)) := by rw [numbered]; exact chart_states _
  have larger : ⇑(matrix model.tables sites (n+1)) '' (unrestricted (size (n+1))).states =
      densities (Bits (n+2)) := by rw [numbered]; exact chart_states _
  have gates : AllGates (densities (Bits (n+1))) (changes (extendable n)
      (matrix model.tables sites n)) := by
    rw [numbered]
    intro U hu
    obtain ⟨g,hg,he⟩ := gate (number n) hu
    exact ⟨conjN U,⟨g,unitary_extends n hg,fun x _ => (he x).symm⟩,fun _ _ => rfl⟩
  have exactG := Spectator.exact_group states larger gates (fun _ h => h.2)
  intro g hg
  rw [numbered] at exactG
  obtain ⟨f,hf,e⟩ := lift_change (extendable n) _ (chart_inj (number n)) hg
  obtain ⟨U,hu,act⟩ := exactG.2 f hf
  obtain ⟨k,hk,eq⟩ := gate (number n) hu
  have same : g = k := by
    apply LinearMap.ext_on (states_span _)
    intro x hx
    apply chart_inj (number n)
    rw [← e,eq,act ((chart_mem (number n) x).mpr hx)]
  exact same.symm ▸ hk

variable {O : Operations (Space (size n))}
  {R : Operations (Space (size (n+1)))}

theorem idle_only_turns (hs : O.states = (family (size n)).states)
    (hr : R.states = (family (size (n+1))).states)
    (idle : Spectator.Idle model.tables n O R) : O.changes ≤ (family (size n)).changes := by
  rw [← extendable_eq]
  intro g hg
  obtain ⟨f,hf,act⟩ := idle g hg
  have a := O.onto g hg
  have b := R.onto f hf
  rw [hs] at a
  rw [hr] at b
  exact ⟨a,f,b,act⟩

/-- On the standard matrix systems, testing just pure products on
the pairs touching bit zero suffices to recover every unitary control
on the whole Hermitian span. -/
theorem turns_of_pure (hn : 1 ≤ n) (hs : O.states = (family (size n)).states)
    (hub : PurePairUse model.tables sites n O) : (family (size n)).changes ≤ O.changes := by
  have laws := ModelOperations.laws O _ (matrix_injective model.tables sites n)
  have all := ManyBits.all_gates (by omega : 2 ≤ n+1) laws
    (StarGates.all_pairs laws 0 hub.first_gates)
  rw [numbered] at all
  intro g hg
  obtain ⟨U,hu,act⟩ := QuantumOperations.change (number n) hg
  obtain ⟨f,⟨k,hk,e⟩,eq⟩ := all _ hu
  have same : g = k := by
    apply LinearMap.ext_on (states_span _)
    intro x hx
    rw [← hs] at hx
    apply chart_inj (number n)
    exact (act x).trans ((eq ⟨x,hx,rfl⟩).symm.trans (e x hx))
  exact same.symm ▸ hk

/-- For the full pair group the condition is also necessary. -/
theorem full_pair_iff (hn : 1 ≤ n) (hs : O.states = (family (size n)).states) :
    LocalUse model.tables sites n pairChanges standard O ↔ (family (size n)).changes ≤ O.changes := by
  constructor
  · intro use
    exact turns_of_pure hn hs (use.pure_pairs exact_pair.1)
  · intro incl j hj R hr
    obtain ⟨g,hg,H⟩ := DeviceExample.pair_use n j hj R hr
    exact ⟨g,incl hg,H⟩

/-- Transposition is an onto change on a single register in isolation. -/
def transposeMap (k : ℕ) : Module.End ℝ (Space k) where
  toFun x := ⟨x.valᵀ,hermitian_mem_span (((mem_span_iff _).mp x.property).transpose)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transpose_allowed (k : ℕ) : transposeMap k ∈ (unrestricted k).changes := by
  change ⇑(transposeMap k) '' (family k).states = (family k).states
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact trans_mem hy
  · intro hx
    exact ⟨transposeMap k x,trans_mem hx,Subtype.ext (transpose_transpose x.val)⟩

theorem transpose_not_turn (k : ℕ) [Nontrivial (Fin k)] :
    transposeMap k ∉ (family k).changes := by
  rintro ⟨U,hu,e⟩
  apply conj_ne_conj_transpose hu (V := 1) (by simp)
  intro A ha
  have h := congrArg (fun f : Module.End ℝ (Space k) =>
    (f ⟨A,hermitian_mem_span ha⟩).val) e
  simp only [conjTranspose_one,one_mul,mul_one]
  exact h.symm

end
end Theory.RegisterExtension
