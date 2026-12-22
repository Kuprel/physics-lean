import math.UniformEdge
import physics.TubeGrowth

/-!
# Cutoff error with a common polynomial weight

Summing the angular estimates starting at n bounds the whole remainder
by a geometric factor times the same weight for every n.
-/
namespace Theory.TubeTail
open HeatInsertions TwoTimeLimit TubeGrowth Filter Topology
noncomputable section

variable {F : ℕ → ℂ × ℂ → ℂ} {G : ℝ → ℝ → ℂ} {d : ℕ}

theorem angular_tail (h : Approx F G) (e : Estimate F G d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ z, inside a z →
      ‖value F z - F n z‖ * (1-a)^d ≤ K*ratio^n := by
  obtain ⟨L,l,b⟩ := increments h e
  refine ⟨∑' j : ℕ, L*ratio^j,tsum_nonneg fun _ => by unfold ratio; positivity,
    fun n a p q z hz => ?_⟩
  have r := sub_pos.mpr q
  have v := converges h (show z ∈ tube from ⟨hz.1.1,hz.2.1⟩)
  have t := ((v.comp (tendsto_add_atTop_nat n)).sub_const (F n z)).norm.mul_const ((1-a)^d)
  have u := (series.mul_left L).hasSum.tendsto_sum_nat.mul_const (ratio^n)
  refine le_of_tendsto_of_tendsto t u (Eventually.of_forall fun m => ?_)
  change ‖F (m+n) z-F n z‖ * (1-a)^d ≤ (∑ j ∈ Finset.range m, L*ratio^j) * ratio^n
  have j : F (m+n) z - F n z = ∑ i ∈ Finset.range m, delta F (i+n) z := by
    symm
    simpa only [delta,add_right_comm _ 1 n,zero_add] using
      (Finset.sum_range_sub (fun i => F (i+n) z) m)
  rw [j]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos r _).le).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,← pow_add]
  exact b a p q _ z hz

theorem tail (h : Approx F G) (e : Estimate F G d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Bound (fun z => value F z - F n z) d (K*ratio^n) := by
  obtain ⟨D,p,b⟩ := angular_tail h e
  refine ⟨D*4^d,by positivity,fun n z y hy uy s t => ?_⟩
  let R := 1+‖z‖
  have k : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let r := y/(4*R)
  have x : 0 < r := by unfold r; positivity
  have v : r*(4*R) = y := div_mul_cancel₀ _ (by positivity)
  have m : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*R)).mpr (by linarith)
  have f : ‖z‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have u := b n (1-r) (by linarith) (by linarith) z
    ⟨angle x ((norm_fst_le z).trans f) (by linarith) (v.le.trans s),
     angle x ((norm_snd_le z).trans f) (by linarith) (v.le.trans t)⟩
  rw [sub_sub_cancel] at u
  rw [← v,mul_pow,← mul_assoc,mul_right_comm D,mul_assoc (D*ratio^n),← mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

end
end Theory.TubeTail
