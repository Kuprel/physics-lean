import math.AdSRadial

/-!
# Radial normal modes in global AdS

The finite hypergeometric recurrence is normalized to one at the boundary.
The eigenvalue equation follows by telescoping the coefficient differences.
-/

namespace Theory.AdSNormal
open Set Filter Finset
open scoped Topology ContDiff
noncomputable section

def coeff (b a : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k : ℝ) - n) * (k + (n:ℝ) + (a+b-1)) /
      ((k+1 : ℝ) * (k+b)) * coeff b a n k

def poly (b a : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), coeff b a n k * x^k

def freq (b a : ℝ) (n : ℕ) := 2*n + (a+b-1)

def mode (d l Δ : ℝ) (n : ℕ) (x : ℝ) :=
  envelope l Δ x * poly (left d Δ) (right d l) n x

variable {a b : ℝ} {n k : ℕ}

theorem coeff_ne (hb : 0 < b) (ha : 0 < a) (hk : k ≤ n) :
    coeff b a n k ≠ 0 := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    have hkn : (k:ℝ) < n := by exact_mod_cast hk
    have ho : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 0 < (k:ℝ) + n + (a+b-1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [coeff]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hkn.ne) hp.ne')
      (by positivity)) (ih (by omega))

theorem poly_smooth (b a : ℝ) (n : ℕ) : ContDiff ℝ 2 (poly b a n) := by
  unfold poly
  fun_prop

@[simp] theorem poly_zero (b a : ℝ) (n : ℕ) : poly b a n 0 = 1 := by
  unfold poly
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [coeff]
  · intro k _ hk
    simp [zero_pow hk]

def diffTerm (c : ℝ) (k : ℕ) (x : ℝ) := c * (k:ℝ) * x^(k-1)
def diff2Term (c : ℝ) (k : ℕ) (x : ℝ) := diffTerm (c * k) (k-1) x

theorem poly_deriv (b a : ℝ) (n : ℕ) :
    deriv (poly b a n) = fun x => ∑ k ∈ range (n+1), diffTerm (coeff b a n k) k x := by
  funext x
  apply HasDerivAt.deriv
  unfold poly
  refine HasDerivAt.fun_sum fun k _ => ?_
  apply ((hasDerivAt_pow k x).const_mul (coeff b a n k)).congr_deriv
  unfold diffTerm
  ring

theorem poly_deriv2 (b a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (poly b a n)) x = ∑ k ∈ range (n+1), diff2Term (coeff b a n k) k x := by
  rw [poly_deriv]
  apply HasDerivAt.deriv
  unfold diffTerm
  refine HasDerivAt.fun_sum fun k _ => ?_
  apply ((hasDerivAt_pow (k-1) x).const_mul (coeff b a n k * k)).congr_deriv
  unfold diff2Term diffTerm
  ring

def edge (b a : ℝ) (n k : ℕ) (x : ℝ) :=
  4 * (k:ℝ) * (k+b-1) * coeff b a n k * x^(k-1)

theorem step (hb : 0 < b) (a : ℝ) (n k : ℕ) (x : ℝ) :
    edge b a n (k+1) x =
      ((freq b a k)^2 - (freq b a n)^2) * (coeff b a n k * x^k) := by
  have h₀ : (k:ℝ) + b ≠ 0 := by positivity
  have h₁ : (k:ℝ) + 1 ≠ 0 := by positivity
  simp only [edge, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, coeff, freq]
  field_simp
  ring

theorem step_difference (hb : 0 < b) (a : ℝ) (n k : ℕ) (x : ℝ) :
    -4*x*(1-x) * diff2Term (coeff b a n k) k x -
      4*(b-(a+b)*x) * diffTerm (coeff b a n k) k x +
      (a+b-1)^2 * (coeff b a n k * x^k) -
      (freq b a n)^2 * (coeff b a n k * x^k) = edge b a n (k+1) x - edge b a n k x := by
  rw [step hb]
  unfold diff2Term diffTerm edge freq
  rcases k with _|_|k
  · simp [sub_mul]
  · simp
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem poly_eigen (hb : 0 < b) (a : ℝ) (n : ℕ) (x : ℝ) :
    jacobi b a (poly b a n) x = (freq b a n)^2 * poly b a n x := by
  unfold jacobi
  rw [poly_deriv2, poly_deriv]
  unfold poly
  apply sub_eq_zero.mp
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_congr rfl (fun k _ => step_difference hb a n k x),
    sum_range_sub (fun k => edge b a n k x), step hb]
  simp [edge]

theorem mode_eigen (d l Δ μ : ℝ) (hm : Δ*(Δ-d) = μ) (hb : 0 < left d Δ)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    radial d l μ (mode d l Δ n) x = (2*n + l + Δ)^2 * mode d l Δ n x := by
  unfold mode
  rw [conjugate _ _ _ _ hm (poly_smooth _ _ _) hx, poly_eigen hb]
  unfold freq left right
  ring

theorem mode_boundary (d l Δ : ℝ) (n : ℕ) :
    Tendsto (fun x => mode d l Δ n x / x^(Δ/2)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ => (1-x)^(l/2)) 0 :=
    ((continuousAt_const (y := (1:ℝ))).sub (continuousAt_id' 0)).rpow_const (by left; norm_num)
  have hv := hc.mul (poly_smooth (left d Δ) (right d l) n).continuous.continuousAt
  have hl : Tendsto (fun x => (1-x)^(l/2) * poly (left d Δ) (right d l) n x)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [Pi.mul_def] using hv.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply Tendsto.congr' _ hl
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := (Real.rpow_pos_of_pos (show 0 < x from hx) (Δ/2)).ne'
  unfold mode envelope powers
  field_simp

end
end Theory.AdSNormal
