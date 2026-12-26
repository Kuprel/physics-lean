import math.PlanarAlgebra

/-!
# Expanding powers of the inverse adjoint dimension

Put D = N² − 1. Multiplication by N² takes D⁻ʳ to D⁻ʳ + D⁻⁽ʳ⁻¹⁾
at positive r and N ≥ 2. This also describes the change of basis
from inverse-dimensional powers to the even rank expansion.
-/
namespace Theory.RankPowers
noncomputable section
set_option autoImplicit false
open PlanarRates UnsolvedTargets.Infrared Filter Topology

def power (r : ℕ) : Series := fun N => ((↑(N^2-1:ℕ):ℝ)⁻¹)^r

def coeff : ℕ → Series
  | 0 => fun j => if j = 0 then 1 else 0
  | r+1 => fun j => if j = 0 then 0 else ((j-1).choose r:ℝ)

theorem pascal (r : ℕ) : shift 1 (coeff (r+1)) = coeff (r+1) + coeff r := by
  funext j
  cases j with
  | zero => cases r <;> simp [shift,coeff]
  | succ j =>
    cases r with
    | zero => simp [shift,coeff]
    | succ r =>
      rw [shift, Nat.add_comm 1]
      simp only [Pi.add_apply, coeff, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]
      ring

theorem step (r : ℕ) :
    next (power (r+1)) (coeff (r+1) 0) =ᶠ[atTop] power (r+1) + power r := by
  filter_upwards [eventually_ge_atTop 2] with N n
  have h : 1 < N^2 := by nlinarith
  have u : 0 < (↑(N^2-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  have v : (N:ℝ)^2 = (↑(N^2-1:ℕ):ℝ)+1 := by exact_mod_cast (Nat.sub_add_cancel h.le).symm
  simp only [next,power,coeff,ite_true,sub_zero,Pi.add_apply]
  rw [v,pow_succ _ r]
  field_simp
  ring

theorem leading_term (r : ℕ) : Tendsto (power r) atTop (𝓝 (coeff r 0)) := by
  change Tendsto (fun N => power r N) atTop _
  cases r with
  | zero => simp [power,coeff]
  | succ r =>
    have a : Tendsto (fun N : ℕ => N^2-1) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (k+1)] with N n
      have h : N ≤ N^2 := by nlinarith
      omega
    have b := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp a)
    simpa [power,coeff,Function.comp_def] using b.pow (r+1)

theorem remainder (h r : ℕ) : Tendsto (err (power r) (coeff r) h) atTop (𝓝 0) := by
  induction h generalizing r with
  | zero =>
    change Tendsto (fun N => err (power r) (coeff r) 0 N) atTop _
    simpa [err] using (leading_term r).sub_const (coeff r 0)
  | succ h ih =>
    cases r with
    | zero =>
      have s : err (power 0) (coeff 0) (h+1) = 0 := by
        funext N
        simp [err,power,coeff,ite_div]
      rw [s]
      exact tendsto_const_nhds
    | succ r =>
      have v := (ih (r+1)).add (ih r)
      rw [add_zero] at v
      refine v.congr' ?_
      filter_upwards [step r,eventually_gt_atTop 0] with N n t
      rw [← err_add,← pascal]
      change _ = (N:ℝ)^(2*(h+1)) * _
      rw [remove t]
      unfold err
      rw [n]

theorem expansion (r : ℕ) : evenExpansion (power r) (coeff r) := fun h => remainder h r

end
end Theory.RankPowers
