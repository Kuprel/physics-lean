import math.HeightRemove
import math.HeightRaw

/-!
# Sum the trace subtraction before taking the relative variation
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Finset

def slope (N q : ℕ) : ℂ :=
  (-(N:ℂ)⁻¹ + -1)^(q+1) - (-(N:ℂ)⁻¹)^(q+1)

def moment (N k q : ℕ) : ℂ :=
  slope N q * ((N:ℂ)-k+q+1) +
    ((q:ℂ)+1) * (-(N:ℂ)⁻¹)^q * (baseline N+N+1)

theorem slope_sum (N q : ℕ) :
    ∑ r ∈ range (q+1), ((q+1).choose r:ℂ) * (-(N:ℂ)⁻¹)^r * (-1:ℂ)^(q+1-r)
      = slope N q := by
  rw [slope,add_pow,sum_range_succ _ (q+1),Nat.choose_self,Nat.sub_self,Nat.cast_one,
    pow_zero,mul_one,mul_one,add_sub_cancel_right]
  exact sum_congr rfl fun _ _ => by ring

theorem split_weighted (N k q r : ℕ) (h : r ≤ q) :
    weight N k q r = (-1:ℂ)^(q+1-r) * ((N:ℂ)-k+q+1) +
      if r = q then baseline N+N+1 else 0 := by
  rw [weight,show q+1-r = q-r+1 by omega,pow_succ]
  split
  · subst r
    rw [Nat.sub_self,pow_zero]
    ring
  ring

theorem moment_sum (N k q : ℕ) :
    ∑ r ∈ range (q+1), ((q+1).choose r:ℂ) * (-(N:ℂ)⁻¹)^r * weight N k q r
      = moment N k q := by
  rw [moment,← slope_sum,sum_mul]
  have e : ((q:ℂ)+1) * (-(N:ℂ)⁻¹)^q * (baseline N+N+1) =
      ∑ r ∈ range (q+1), if r = q then
        ((q+1).choose r:ℂ) * (-(N:ℂ)⁻¹)^r * (baseline N+N+1) else 0 := by
    rw [sum_ite_eq',ite_eq_left (by simp),Nat.choose_succ_self_right,Nat.cast_succ]
  rw [e,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [split_weighted _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hr)),mul_add,
    ← mul_assoc,mul_ite,mul_zero]

variable {N k q : ℕ} [NeZero N]

theorem projected (p : relative N) (h : k ≤ N) (d : q ≤ k) :
    correction q p (solve N (physical N k h)) =
      moment N k q * ((N-k+1:ℕ).ascFactorial q:ℂ) *
        ⟪particleVector N p,giant N (k-q) (by omega)⟫_ℂ := by
  change test p (q+1) (eliminate N k (columnTable N k h)) = _
  rw [passthrough _ _ _ _ d,← moment_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro r hr
  have b := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [combine,test,step h d b,map_smul,inner_smul_right,overlap]
  ring

def factor (N q : ℕ) : ℂ := -(-1:ℂ)^q * (dressing N q:ℂ)

theorem nonzero_factor (N : ℕ) (d : 2 ≤ q) : factor N q ≠ 0 := by
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    (Complex.ofReal_ne_zero.mpr (positive_dressing d N).ne')

def changeAt (N k q : ℕ) : ℂ := -((q:ℂ)+2) * moment N k q / factor N q

theorem change_mul (u : 2 ≤ q) (N k : ℕ) :
    changeAt N k q * amplitude N k q =
      -((q:ℂ)+2) * moment N k q * ((N-k+1:ℕ).ascFactorial q:ℂ) := by
  change -((q:ℂ)+2) * moment N k q / factor N q *
    (factor N q * _) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (nonzero_factor N u)]

theorem response (p : relative N) (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 *
      (⟪particleVector N p,mode N q false y (giant N k h)⟫_ℂ -
       ⟪particleVector N p,particleVector N (erase q (solve N (physical N k h)))⟫_ℂ)) atTop
      (𝓝 (changeAt N k q *
        ⟪particleVector N p,particleVector N (erase q (solve N (physical N k h)))⟫_ℂ)) := by
  have a := first p (solve N (physical N k h)) q
  rw [projected p h d,giant_drop h d (by omega),map_smul,inner_smul_right] at a
  rw [giant_drop h d (by omega),map_smul,inner_smul_right,← mul_assoc,change_mul u]
  rw [← mul_assoc,← mul_assoc] at a
  exact a

end
end Theory.Giant.Sea.Height
