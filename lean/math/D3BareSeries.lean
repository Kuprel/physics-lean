import math.D3LadderSeries

/-!
# Finite-rank coefficients of the uncentered light norm

The normalized sum of occupied-level contributions extends to
an even polynomial in the inverse rank. Each summand is a product
of shifted linear factors.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Finset

def shifted (q : ℕ) (b t : ℝ) := ladder q (1+b*t) t
def bareSeries (q : ℕ) (t : ℝ) := ∑ i ∈ range q, shifted q (i-(q:ℝ)) t

variable {N q : ℕ}

theorem shifted_product (q : ℕ) (b t : ℝ) :
    shifted q b t = ∏ j ∈ range q, (1+(b+j+1)*t) := by
  unfold shifted
  induction q with
  | zero => simp [ladder]
  | succ r ih =>
    rw [ladder,ih,prod_range_succ]
    ring

theorem reflected (q i : ℕ) (h : i < q) (t : ℝ) :
    shifted q (((q-1-i:ℕ):ℝ)-q) t = shifted q (i-(q:ℝ)) (-t) := by
  rw [shifted_product,shifted_product,← prod_range_reflect
    (fun j => 1+((i:ℝ)-q+j+1)*(-t)) q]
  apply prod_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.cast_sub (by omega : i ≤ q-1),Nat.cast_sub (by omega : j ≤ q-1),
    Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  ring

theorem bare_even (q : ℕ) (t : ℝ) : bareSeries q (-t) = bareSeries q t := by
  unfold bareSeries
  rw [← sum_range_reflect (fun i => shifted q (i-(q:ℝ)) t) q]
  exact sum_congr rfl fun i hi => (reflected q i (mem_range.mp hi) t).symm

theorem bare_cont (q : ℕ) : Continuous (bareSeries q) := by
  apply continuous_finsetSum
  intro i _
  exact (ladder_cont q).comp ((continuous_const.add
    (continuous_const.mul continuous_id)).prodMk continuous_id)

theorem bare_origin (q : ℕ) : bareSeries q 0 = q := by
  simp [bareSeries,shifted,ladder_zero]

theorem bare_eq (d : 0 < q) (h : q ≤ N) :
    bare N q / (N:ℝ)^q = bareSeries q (N:ℝ)⁻¹ := by
  rw [bare,ite_eq_right d.ne',sum_Ico_eq_sum_range,Nat.sub_sub_self h,sum_div,bareSeries]
  apply sum_congr rfl
  intro i hi
  have v := mem_range.mp hi
  have s : N-q+i = N-(q-i) := by omega
  rw [s,← scaled_eq (by omega) (by omega),scaled,shifted]
  congr 2
  rw [radiusSq,Nat.cast_sub v.le]
  ring

def linearTerm (q : ℕ) (b : ℝ) := q*b + triangle q

def squareTerm (q : ℕ) (b : ℝ) :=
  (q:ℝ)*(q-1)*b^2/2 + (q-1:ℝ)*triangle q*b + q*(q-1:ℝ)*(q+1)*(3*q+2)/24

def rest : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | q+1, b, t => (b+q+1)*squareTerm q b + (1+(b+q+1)*t)*rest q b t

theorem rest_cont (q : ℕ) (b : ℝ) : Continuous (rest q b) := by
  induction q with
  | zero => exact continuous_const
  | succ r ih =>
    change Continuous (fun t => _ + (1+(b+(r:ℝ)+1)*t)*rest r b t)
    fun_prop

theorem shifted_expansion (q : ℕ) (b t : ℝ) :
    shifted q b t = 1 + t*linearTerm q b + t^2*squareTerm q b + t^3*rest q b t := by
  induction q with
  | zero => simp [shifted,ladder,linearTerm,triangle,squareTerm,rest]
  | succ r ih =>
    unfold shifted at *
    rw [ladder,ih,rest]
    unfold linearTerm squareTerm triangle
    push_cast
    ring

theorem linear_sum (q m : ℕ) :
    (∑ i ∈ range m, linearTerm q (i-(q:ℝ))) = (q:ℝ)*m*((m:ℝ)-q)/2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,linearTerm,triangle]
    push_cast
    ring

theorem quadratic_sum (m : ℕ) (a b c : ℝ) :
    (∑ i ∈ range m, (a*(i:ℝ)^2+b*i+c)) =
      a*m*(m-1)*(2*(m:ℝ)-1)/6 + b*m*(m-1:ℝ)/2+c*m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

def genusOne (q : ℕ) := (q:ℝ)^2*(q-1)*(q+1)*(q-2)/24

theorem square_sum (q : ℕ) :
    (∑ i ∈ range q, squareTerm q (i-(q:ℝ))) = genusOne q := by
  let a := (q:ℝ)*(q-1)/2
  let b := (q-1:ℝ)*triangle q - 2*a*q
  have e (i : ℕ) : squareTerm q (i-(q:ℝ)) =
      a*(i:ℝ)^2 + b*i + squareTerm q (-(q:ℝ)) := by
    unfold squareTerm b a
    ring
  simp_rw [e]
  rw [quadratic_sum]
  unfold genusOne b a squareTerm triangle
  ring

def bareCorrection (q : ℕ) (t : ℝ) :=
  genusOne q + t * ∑ i ∈ range q, rest q (i-(q:ℝ)) t

theorem bare_correction_cont (q : ℕ) : Continuous (bareCorrection q) :=
  continuous_const.add (continuous_id.mul
    (continuous_finsetSum _ fun _ _ => rest_cont _ _))

theorem bare_expansion (q : ℕ) (t : ℝ) :
    bareSeries q t = q + t^2 * bareCorrection q t := by
  unfold bareSeries
  simp_rw [shifted_expansion]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← mul_sum,← mul_sum,linear_sum,square_sum,bareCorrection]
  ring

end
end Theory.Giant.Sea.FiniteRank
