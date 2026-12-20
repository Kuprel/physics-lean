import math.BMNBetheBounds
import math.BMNBetheScaled

/-!
# Existence at every finite charge in the physical band
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

def residual (J n : ℕ) (g d x : ℝ) :=
  ((J:ℝ)+1)*x - phaseSize n - x*(freq J g x-1)*response d x (freq J g x)

variable {J n : ℕ} {d g x : ℝ}

theorem residual_eq (J n : ℕ) (d : ℝ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    residual J n g d x = ((J:ℝ)+2)*x - phaseSize n -
      alpha x (freq J g x) - d*dressing x (freq J g x) := by
  have k := sub_smul_dslope arctan 0 (changeAngle x (freq J g x))
  rw [sub_zero,arctan_zero,sub_zero,smul_eq_mul,← angle_identity
    ⟨by linarith [hx.1,pi_pos],hx.2⟩ (freq_pos J hg x),changeAngle] at k
  rw [residual,response,dressing,changeAngle,alpha]
  linear_combination -k

theorem solution_iff (J n : ℕ) (d : ℝ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    Solution J n g d x ↔ residual J n g d x = 0 := by
  rw [residual,sub_eq_zero]
  exact ⟨fun h => h.factored hg,fun h => ⟨hx.1,hx.2,(branch_iff J n d
    ⟨by linarith [hx.1,pi_pos],hx.2⟩ (freq_pos J hg x)).mpr h⟩⟩

theorem residual_continuous (J n : ℕ) (d : ℝ) (hg : 0 ≤ g) (hx : x ∈ Ico 0 (π/2)) :
    ContinuousAt (residual J n g d) x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2⟩
  have hs : sinc x ≠ 0 := by
    rcases hx.1.eq_or_lt with q|q
    · simp [← q]
    rw [sinc_of_ne_zero q.ne']
    exact div_ne_zero (sin_pos_of_pos_of_lt_pi q (by linarith [hx.2,pi_pos])).ne' q.ne'
  have w : ContinuousAt (freq J g) x := by unfold freq band waveNumber; fun_prop
  have a : ContinuousAt (fun y => response d y (freq J g y)) x :=
    response_limit d tendsto_id w hc hs (freq_pos J hg x)
  exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sub
    ((continuousAt_id.mul (w.sub continuousAt_const)).mul a)

theorem finite_solution (hg : 0 ≤ g) (hd : 0 ≤ d) (hn : 0 < n) (h : 2*n ≤ J) :
    ∃ x, Solution J n g d x := by
  have a : 0 < angle J n := by unfold angle; positivity
  have b : angle J n ∈ Ioo 0 (π/2) := ⟨a,angle_lt h⟩
  have lo : residual J n g d 0 < 0 := by
    simpa [residual] using (show 0 < phaseSize n by unfold phaseSize; positivity)
  have hi : 0 ≤ residual J n g d (angle J n) := by
    rw [residual_eq J n d hg b]
    have w := freq_ge J hg (angle J n)
    have k : ((J:ℝ)+1)*angle J n = phaseSize n := nodes J n
    linarith [mul_nonpos_of_nonneg_of_nonpos hd (dressing_bound b w).2,(alpha_interval b w).2]
  have c : ContinuousOn (residual J n g d) (Icc 0 (angle J n)) :=
    fun _ u => (residual_continuous J n d hg ⟨u.1,u.2.trans_lt b.2⟩).continuousWithinAt
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc a.le c (show (0:ℝ) ∈ Icc _ _ from ⟨lo.le,hi⟩)
  have p : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact lo.ne e)
  exact ⟨x,(solution_iff J n d hg ⟨p,hx.2.trans_lt b.2⟩).mpr e⟩

end
end Theory.PlaneWave.Bethe
