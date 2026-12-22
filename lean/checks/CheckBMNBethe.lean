import math.BMNBetheMatch

/-! # Two finite spectra from exponentiated scattering rules -/
namespace CheckBMNBethe
set_option autoImplicit false
open Theory.PlaneWave Theory.PlaneWave.Bethe Real Filter Topology Set

theorem separated (J : ℕ) (h : 2 ≤ J) (g : ℝ) (hg : 0 < g) :
    level J 1 g 1 < level J 1 g 0 :=
  level_strict (by decide) h hg ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one

theorem paired {M J : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hJ : Tendsto J atTop atTop) (d : ℝ) (hd : d ∈ Icc 0 1) :
    Agreement atTop M J 1 d 1 ↔ d = 1 ∧
      Tendsto (fun i => ((M i:ℝ)+1)^2/(J i:ℝ)) atTop (𝓝 0) :=
  match_iff zero_lt_one (by decide) hd hM hJ

theorem first_mode :
    Tendsto (fun J : ℕ => J*(level J 1 1 0-2*√2)) atTop (𝓝 (1-2*√2)) ∧
    Tendsto (fun J : ℕ => J*(level J 1 1 1-2*√2)) atTop (𝓝 (-2)) := by
  have a := level_rate (g := 1) zero_le_one (left_mem_Icc.mpr zero_le_one)
    (n := 1) (by decide)
  have b := level_rate (g := 1) zero_le_one (right_mem_Icc.mpr zero_le_one)
    (n := 1) (by decide)
  rw [bare_formula zero_le_one] at a
  rw [(matches_iff zero_lt_one (by decide : 0 < 1) _).mpr rfl] at b
  have k : -4/√2 + 1 = 1-2*√2 := by
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [bulkEnergy,frequency,one_add_one_eq_two] at a b
  rw [k] at a
  exact ⟨a,b⟩

#print axioms dressing_sum
#print axioms closed_form
#print axioms Solution.scattering
#print axioms Solution.interval
#print axioms unique_solution
#print axioms level_strict
#print axioms common_expansion
#print axioms level_weak
#print axioms every_sequence
#print axioms level_rate
#print axioms gap_rate
#print axioms third_order
#print axioms string_iff
#print axioms match_iff
#print axioms first_mode

end CheckBMNBethe
