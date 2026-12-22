import math.D3Coincidence

/-!
# Tests of spherical giants against the trace dual
-/
namespace ColumnChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Giant Theory.Giant.Sea MatrixOscillator Filter Topology
open scoped InnerProductSpace

theorem rank_four : alignment 4 4 = 672/697 := by
  rw [alignment_eq (by decide) le_rfl]
  have s := (share_relation (by decide : 1 < 4) le_rfl).2
  norm_num [remainder,retained,Finset.sum_range_succ,Sea.term,Nat.ascFactorial_succ,
    Nat.factorial] at s ⊢
  linarith

theorem maximal (n : ℕ) :
    (∃ z : ℂ, z ≠ 0 ∧ Slater.single (n+2) (n+2) = z • boundary (n+2) (n+2) le_rfl) ↔
      n ≤ 1 := by
  rw [same_ray (by omega) le_rfl]
  omega

theorem large : Tendsto (fun N => alignment N N) atTop (𝓝 1) := maximal_alignment

theorem charge_four : Tendsto (fun N => alignment N 4) atTop (𝓝 (2/3)) := by
  convert fixed_alignment (by decide : 1 < 4) using 2
  norm_num [Finset.sum_range_succ,Nat.factorial]

#print axioms read_maximal
#print axioms image_column
#print axioms projected_norm
#print axioms survival
#print axioms one_removed
#print axioms third
#print axioms lost
#print axioms optimal
#print axioms growing
#print axioms pairing
#print axioms exact_overlap
#print axioms share_bounds
#print axioms same_ray
#print axioms rank_four
#print axioms maximal
#print axioms macroscopic
#print axioms large
#print axioms charge_four

end
end ColumnChecks
