import math.SingletLeading
import math.ColourPolynomial

/-!
# Strong large-colour limit of arbitrary singlet preparations

The ambient collective Hilbert space is fixed. The finite-rank vector is
the sum of a known multiple of the free boson state and an orthogonal
correction. The norm of the latter is at most C(x) / √D.
-/
namespace Theory.SingletLeading
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters SingletMinor ColourPolynomial Filter Topology
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D k r : ℕ}

def scaled (D : ℕ) (x : Slots k → H) := weight D ^ k • assemble D x

def amplitude (D k r : ℕ) : ℝ := Real.sqrt ((D.choose r:ℝ) / (D:ℝ)^k)

def correction (D : ℕ) (x : Slots k → H) : Fock (Fock H) :=
  ∑ r ∈ Finset.range k, (amplitude D k r : ℂ) • layer x r

theorem factor (D k r : ℕ) :
    (amplitude D k r : ℂ) = weight D ^ k * (Real.sqrt (D.choose r) : ℂ) := by
  have e : Real.sqrt ((D:ℝ)^k) = Real.sqrt D ^ k := by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ,Real.sqrt_mul (by positivity),h,pow_succ]
  rw [amplitude,Real.sqrt_div (by positivity),e,div_eq_inv_mul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,weight,inv_pow]

theorem truncate (D : ℕ) (x : Slots k → H) :
    scaled D x = ∑ r ∈ Finset.range (k+1), (amplitude D k r : ℂ) • layer x r := by
  simp only [scaled,assemble,Finset.smul_sum,smul_smul,factor]
  rcases le_total D k with h|h
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j _ u
    have b : D < j := Nat.le_of_not_gt (fun z => u (Finset.mem_range.mpr z))
    simp [Nat.choose_eq_zero_of_lt b]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro j _ u
  have b : k < j := Nat.le_of_not_gt (fun z => u (Finset.mem_range.mpr z))
  rw [layer_zero x (by simpa using b : Fintype.card (Fin k) < j),smul_zero]

theorem split (d : 0 < D) (x : Slots k → H) :
    scaled D x = correction D x +
      (Real.sqrt (avoid k (D:ℝ)⁻¹) : ℂ) • leading x := by
  rw [truncate,Finset.sum_range_succ,top,smul_smul,← Complex.ofReal_mul,amplitude,
    ← Real.sqrt_mul (by positivity),div_mul_eq_mul_div,mul_comm (D.choose k:ℝ),
    ← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,← evaluate d]
  rfl

theorem orthogonal (D : ℕ) (x y : Slots k → H) :
    ⟪correction D x,leading y⟫_ℂ = 0 := by
  have e : (Real.sqrt (k.factorial:ℝ) : ℂ) ≠ 0 := by
    have := Nat.factorial_pos k
    exact_mod_cast (show Real.sqrt (k.factorial:ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ e
  rw [mul_zero,← inner_smul_right,← top,correction,sum_inner]
  apply Finset.sum_eq_zero
  intro i hi
  rw [inner_smul_left,SingletClusters.orthogonal x y (Finset.mem_range.mp hi).ne,mul_zero]

theorem size (d : 0 < D) (e : r < k) :
    amplitude D k r ≤ (Real.sqrt (D:ℝ))⁻¹ := by
  rw [amplitude,← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  have a : 1 ≤ (D:ℝ) := by exact_mod_cast d
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (D:ℝ)^r * D := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow D r) (by positivity)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ a e

theorem error_bound (d : 0 < D) (x : Slots k → H) :
    ‖correction D x‖ ≤ (Real.sqrt (D:ℝ))⁻¹ * ∑ r ∈ Finset.range k, ‖layer x r‖ := by
  rw [correction,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amplitude D k r from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (size d (Finset.mem_range.mp hr)) (norm_nonneg _)

theorem vanishing (x : Slots k → H) :
    Tendsto (fun D => correction D x) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have m := t.sqrt.mul_const (∑ r ∈ Finset.range k, ‖layer x r‖)
  simp only [Function.comp_def,Real.sqrt_inv,Real.sqrt_zero,zero_mul] at m
  apply squeeze_zero_norm' _ m
  filter_upwards [eventually_gt_atTop 0] with D d using error_bound d x

theorem strong (x : Slots k → H) :
    Tendsto (fun D => scaled D x) atTop (𝓝 (leading x)) := by
  have m := (vanishing x).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ColourPolynomial.limit k).sqrt).smul
      (tendsto_const_nhds (x := leading x)))
  simp only [Real.sqrt_one,Complex.ofReal_one,one_smul,zero_add] at m
  refine m.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D d using (split d x).symm

end
end Theory.SingletLeading
