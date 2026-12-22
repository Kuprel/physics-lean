import math.DropletCellSpacing

/-! # Tests of higher-harmonic calibration from occupied orbitals -/
namespace DropletCellChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison
open FiniteRank Harmonics Filter Topology

theorem sixth_rank :
    Cell.centered 6 4 = 4270 ∧ Cell.centered 6 5 = 308000/9 ∧
      Cell.centered 6 6 = 2745155/9 := by
  simp only [Cell.center_formula,Cell.shift_choose]
  norm_num [Cell.lowerTrace,Finset.sum_range_succ,Nat.descFactorial,Nat.choose,Nat.factorial]

theorem fourth_to_sixth :
    Tendsto (fun N : ℕ => (N:ℝ)^2 *
      (spacing (Cell.reading N (chargeAt (1/2) N)) 4 - Flux.cell N))
      atTop (𝓝 (-3)) ∧
    Tendsto (fun N : ℕ => (N:ℝ)^2 *
      (spacing (extremal N (chargeAt (1/2) N)) 4 - Flux.cell N))
      atTop (𝓝 (-3)) := by
  have p : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have h : ∀ᶠ N in atTop, chargeAt (1/2) N ≤ N := .of_forall (charge_bound p.2.le)
  have e := charge_limit p.1.le
  rw [← show Harmonics.second 4 (1/2) = -3 by norm_num [Harmonics.second]]
  exact ⟨cell_spacing h e p le_rfl,matrix_spacing h e p le_rfl⟩

#print axioms Cell.Disk.unique
#print axioms Cell.Disk.occupied_trace
#print axioms Cell.recover
#print axioms Cell.gram_integral
#print axioms Cell.points
#print axioms Cell.translate
#print axioms Cell.center_formula
#print axioms Cell.nonnegative
#print axioms Cell.positive
#print axioms Cell.model_iff
#print axioms Cell.realization
#print axioms Cell.no_dipole
#print axioms Cell.affine
#print axioms Cell.quadratic_agreement
#print axioms cell_weight
#print axioms cell_split
#print axioms cell_all_orders
#print axioms cell_spacing
#print axioms sixth_rank
#print axioms fourth_to_sixth

end
end DropletCellChecks
