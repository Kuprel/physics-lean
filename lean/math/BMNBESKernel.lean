import math.BMNBESArctan
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# A continuous phase kernel with a uniform weak-coupling estimate
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def weight (p m : ℕ) : ℝ := 1 / ((m:ℝ)+1)^p
def zetaSum (p : ℕ) := ∑' m : ℕ, weight p m
def piece (y : ℝ) (m : ℕ) := offset (y/((m:ℝ)+1))
def kernel (y : ℝ) := 2 * ∑' m : ℕ, piece y m

theorem weight_pos (p m : ℕ) : 0 < weight p m := by unfold weight; positivity

theorem weights {p : ℕ} (hp : 1 < p) : Summable (weight p) := by
  simpa only [Nat.cast_add,Nat.cast_one] using!
    (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr hp)

theorem zeta_pos {p : ℕ} (hp : 1 < p) : 0 < zetaSum p :=
  (weights hp).tsum_pos (fun i => (weight_pos p i).le) 0 (weight_pos p 0)

theorem piece_bound {y b : ℝ} (h : |y| ≤ b) (m : ℕ) :
    ‖piece y m‖ ≤ b^3/3 * weight 3 m := by
  rw [Real.norm_eq_abs,piece]
  apply (offset_bound _).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)+1),weight,div_pow,
    show |y|^3 / ((m:ℝ)+1)^3 / 3 = |y|^3/3 * (1 / ((m:ℝ)+1)^3) by ring]
  gcongr

theorem pieces (y : ℝ) : Summable (piece y) :=
  Summable.of_norm_bounded ((weights (p := 3) (by decide)).mul_left (|y|^3/3)) (piece_bound le_rfl)

theorem kernel_cont : Continuous kernel := by
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_const_nhds.mul
  refine tendsto_tsum_of_dominated_convergence
    ((weights (p := 3) (by decide)).mul_left ((|y|+1)^3/3)) ?_ ?_
  · intro m
    exact (show Continuous (fun z => piece z m) by unfold piece offset; fun_prop).continuousAt
  filter_upwards [continuous_abs.continuousAt.eventually (ge_mem_nhds
    (show |y| < |y|+1 by linarith))] with z hz
  exact piece_bound hz

theorem kernel_neg (y : ℝ) : kernel (-y) = -kernel y := by
  simp only [kernel,piece,neg_div,offset_neg,tsum_neg,mul_neg]

theorem kernel_zero : kernel 0 = 0 := by simp [kernel,piece,offset_zero]

theorem kernel_bound (y : ℝ) : |kernel y| ≤ 2*(|y|^3/3)*zetaSum 3 := by
  have u := (weights (p := 3) (by decide)).mul_left (|y|^3/3)
  have t := (pieces y).norm.tsum_le_tsum (piece_bound (le_refl |y|)) u
  rw [tsum_mul_left] at t
  rw [kernel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (pieces y).norm).trans t)
    (by norm_num)


theorem kernel_weak {y : ℝ} (hy : 0 ≤ y) :
    |kernel y + (2/3)*zetaSum 3*y^3| ≤ (2/5)*zetaSum 5*y^5 := by
  let e (m : ℕ) := piece y m + (y^3/3)*weight 3 m
  have h (m : ℕ) : 0 ≤ e m ∧ e m ≤ (y^5/5)*weight 5 m := by
    have a : 0 ≤ y/((m:ℝ)+1) := by positivity
    have b := offset_cubic a
    have c := offset_fifth a
    unfold e piece weight
    rw [show y^3/3*(1/((m:ℝ)+1)^3)=(y/((m:ℝ)+1))^3/3 by rw [div_pow]; ring,
      show y^5/5*(1/((m:ℝ)+1)^5)=(y/((m:ℝ)+1))^5/5 by rw [div_pow]; ring]
    exact ⟨b,c⟩
  have a := (pieces y).add ((weights (p := 3) (by decide)).mul_left (y^3/3))
  have b := (weights (p := 5) (by decide)).mul_left (y^5/5)
  have d : Summable e := a
  have l : 0 ≤ ∑' m, e m := tsum_nonneg (fun m => (h m).1)
  have t := d.tsum_le_tsum (fun m => (h m).2) b
  have q : kernel y + (2/3)*zetaSum 3*y^3 = 2*(∑' m, e m) := by
    unfold kernel zetaSum e
    rw [(pieces y).tsum_add ((weights (by decide)).mul_left _),tsum_mul_left]
    ring
  rw [q,abs_of_nonneg (by positivity : 0 ≤ 2*(∑' m, e m))]
  rw [tsum_mul_left] at t
  unfold zetaSum
  linarith

end
end Theory.PlaneWave.BES
