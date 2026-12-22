import math.AdSDelayCone

/-!
# A lower bound on the time needed to approach trapping

The bound applies at any event of the solution with 4x ≤ 1.
It compares that event to the whole radial interval [x,2x] at
any other time, including the initial slice. The logarithmic
time delay uses the boundary clock, in units of the radius x.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t u x y K D ε : ℝ} {k : ℕ}

theorem cap_four (v : 0 < y) (e : y ≤ 1/2) : (4+2)*y^2 ≤ 4-2 := by
  linarith only [pow_le_pow_left₀ v.le e 2]

variable (h : s.solves T) (p : t ∈ Icc (0:ℝ) T) (l : 0 < x)
include h p l

theorem nearby (w : u ∈ Icc (0:ℝ) T) (k₀ : 1 ≤ K) (cap : (K+2)*(2*x)^2 ≤ K-2)
    (r : 2*x ≤ 1) (z : |boundaryTime s u-boundaryTime s t| ≤ D) :
    ∃ y ∈ Icc x (2*x), s.A (u,y) ≤ s.A (t,x)*exp (K*D/x) := by
  have a : x ∈ interiorRadius := small_radius l (by linarith only [l,r])
  have c := pos h p (Ioo_subset_Icc_self a)
  have v : 0 < K := one_pos.trans_le k₀
  rcases le_total 1 (s.A (t,x)*exp (K*D/x)) with e|e
  · exact ⟨x,⟨le_rfl,by linarith only [l]⟩,(A_le h w a).trans e⟩
  let y := delayRadius x (s.A (t,x)) K D
  have n : x ≤ y := (delay_zero _ _ _).symm.le.trans
    (delay_mono l c.le v ((abs_nonneg _).trans z))
  have m : y ≤ 2*x := by
    apply (delay_room l c.le v e).trans
    have j : 1*x/K ≤ x := (div_le_iff₀ v).mpr (by
      linarith only [mul_le_mul_of_nonneg_left k₀ l.le])
    linarith only [j]
  have b : y ∈ interiorRadius := small_radius (l.trans_le n) (m.trans r)
  have f := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.1.le m 2)
    (by positivity : 0 ≤ K+2)).trans cap
  exact ⟨y,⟨n,m⟩,(delay_bound h p a b v f le_rfl w z).trans_eq (delay_factor l v _ _)⟩

theorem initial_delay (q : s.small k ε) (k₀ : 1 ≤ K)
    (cap : (K+2)*(2*x)^2 ≤ K-2) (r : 2*x ≤ 1) :
    x * log ((99/100) / s.A (t,x)) ≤ K * boundaryTime s t := by
  have g : |boundaryTime s 0-boundaryTime s t| ≤ boundaryTime s t := by
    rw [time_zero,zero_sub,abs_neg,abs_of_nonneg (p.1.trans (clock_ge h p))]
  obtain ⟨y,b,j⟩ := nearby h p l (left_mem_Icc.mpr (p.1.trans p.2)) k₀ cap r g
  have v := (q y (Ioo_subset_Icc_self (small_radius (l.trans_le b.1) (b.2.trans r)))).1.trans j
  have c := pos h p (Ioo_subset_Icc_self (small_radius l (by linarith only [r,l])))
  rw [mul_comm,← le_div_iff₀ l,log_le_iff_le_exp (by positivity),div_le_iff₀ c,mul_comm]
  exact v

theorem logarithmic_delay (q : s.small k ε) (r : 4*x ≤ 1) :
    x * log ((99/100) / s.A (t,x)) ≤ 4 * boundaryTime s t :=
  initial_delay h p l q (by norm_num) (cap_four (by positivity) (by linarith only [r]))
    (by linarith only [r])

end
end Theory.AdSConcentration
