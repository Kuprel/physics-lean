import math.FrameReconstruction

/-!
# Limits of the reconstruction claim

The family of complex frame laws is specified mathematically. The same
conclusion for every abstract family would fail on dimension grounds.
Even with the right dimension, states and questions, a proposed family
can lack the symmetries demanded by the conclusion.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateCount QuantumTheory StateAutomorphisms StateEffects KadisonWigner
open scoped ComplexOrder

theorem dimension_bound {F : ℕ → System} {O : Family F} {n : ℕ}
    (h : Reconstructed O n) : n^2 ≤ (F n).count := by
  obtain ⟨C,hc⟩ := h
  have le : Herm (Fin n) ≤ LinearMap.range C := by
    intro X hx
    refine on_hermitian (P := fun A => A ∈ LinearMap.range C) (zero_mem _) ?_
      (fun a _ hy => Submodule.smul_mem _ a hy)
      (fun _ _ hy hz => sub_mem hy hz) X hx
    intro A ha
    obtain ⟨x,_,e⟩ := hc.states.surjOn ha
    exact ⟨x,e⟩
  rw [← Composite.hermitian_count]
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le C)

/-- No choice of questions, states, or controls on the classical
weight space can reconstruct the full matrix model at size two or more. -/
theorem classical_obstruction (O : Family classicalSystem) {n : ℕ} (hn : 2 ≤ n) :
    ¬ Reconstructed O n := by
  intro h
  have eq : (classicalSystem n).count = n := by
    rw [System.count,(classicalEquiv n).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have le := dimension_bound h
  rw [eq] at le
  nlinarith

/-- The original laws and questions with the identity as the sole change. -/
def fixedFamily : Family system := fun n => {
  states := (family n).states
  changes := ⊥
  effects := (family n).effects
  valid := (family n).valid
  onto := by
    intro g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact Set.image_id _ }

/-- A chart cannot create a missing symmetry. -/
theorem fixed_obstruction : ¬ Reconstructed fixedFamily 2 := by
  rintro ⟨C,hc⟩
  have hu : Qubit.σxᴴ * Qubit.σx = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σx,Matrix.one_apply]
  have h : basisP (0 : Fin 2) ∈ densities (Fin 2) := ketbra_mem (by simp)
  obtain ⟨x,hx,e⟩ := hc.states.surjOn h
  obtain ⟨g,hg,gate⟩ := hc.gate _ hu
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  have impossible : basisP (0 : Fin 2) = conjN Qubit.σx (basisP (0 : Fin 2)) := by
    rw [← e]
    exact gate x hx
  have entry := congrArg (fun A => A 0 0) impossible
  simp only [conjN_apply,basisP_eq,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at entry
  norm_num [Matrix.single_apply,Qubit.σx] at entry

/-- The numerical count alone, even at all sizes, cannot replace the hypotheses
of a theorem about an unspecified family. -/
theorem no_universal_reconstruction :
    ¬ ∀ (F : ℕ → System.{0}) (O : Family F), (∀ n, (F n).count = n^2) →
      ∀ n, 1 ≤ n → Reconstructed O n :=
  fun universal => fixed_obstruction (universal system fixedFamily system_count 2 (by decide))

end
end Theory.FrameTheory
