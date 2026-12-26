import math.BMNCutoffCharge

/-!
# An open interval excluded for every growing pair cutoff
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology
variable {ι : Type*} {F : Filter ι} [F.NeBot] {M : ι → ℕ} {z : ι → ℝ} {g b : ℝ} {n : ℕ}

theorem excluded (hg : 0 < g) (r : Regime F M z)
    (lo : Modes.shift g n < b) (hi : b < light g n^2) :
    ¬ Realized F M z g n b := by
  rintro ⟨e,h,he,t⟩
  have a := (t.mul (offset_one hg r he)).sub (initial_limit hg r he)
  have v := (change_limit hg r he).sub (t.mul (det_limit hg r he))
  have neg : -(light g n^2 * slope g) - b * -slope g < 0 := by
    rw [show -(light g n^2 * slope g) - b * -slope g = (b-light g n^2)*slope g by ring]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hi) (by unfold slope; positivity)
  rw [mul_one] at a
  have bad : ∀ᶠ _i in F, False := by
    filter_upwards [a.eventually (lt_mem_nhds (sub_pos.mpr lo)),v.eventually (gt_mem_nhds neg),
      he.eventually (regular_near hg n),r.grows.eventually (eventually_ge_atTop n),r.positive,h]
      with i p q reg hn hz hl
    have k : 0 < load (M i) (z i) := mul_pos hz (pow_pos (count_pos _) 2)
    exact (ne_of_gt (lt_trans (mul_neg_of_pos_of_neg k q) p)) (isolate hg.le hn hz reg hl)
  obtain ⟨_,x⟩ := bad.exists
  exact x

theorem light_square (hg : 0 ≤ g) (hn : 0 < n) :
    light g n ^ 2 = 1/(2*(1+g*(n:ℝ)^2)) := by
  rw [light,div_pow,mul_pow,Modes.size_sq,Modes.multiplicity,ite_eq_right hn.ne',
    square_frequency hg,one_pow,mul_one,mul_comm]

end
end Theory.PlaneWave.Cutoff
