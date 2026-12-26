import Mathlib
import math.Irreducible

/-!
# Stable evaluation of a wall prediction

Maximize 2ra − ma² over |a| ≤ M. At the true marginal m and
numerator r the maximum is r²/m if the underlying observable is
bounded by M. Rounding m and r costs at most M² and 2M times
the respective absolute errors. No lower bound on m enters.
-/
namespace Theory.WallEnvelope
set_option autoImplicit false

section
variable {K : Type} [Field K] [LinearOrder K]

def choice (M m r : K) := if m*M ≤ r then M else if r ≤ -(m*M) then -M else r/m

def score (m r a : K) := 2*r*a-m*a^2

def envelope (M m r : K) := score (max m 0) r (choice M (max m 0) r)

end

theorem cast (M m r : ℚ) :
    ((envelope M m r:ℚ):ℝ) = envelope (M:ℝ) m r := by
  unfold envelope score choice
  push_cast
  norm_cast
  split_ifs <;> push_cast <;> ring

variable {M m r a δ : ℝ}

theorem optimal (p : 0 ≤ M) (h : 0 ≤ m) :
    |choice M m r| ≤ M ∧
      ∀ a, |a| ≤ M → score m r a ≤ score m r (choice M m r) := by
  have work {a : ℝ} (x : ℝ) (t : 0 ≤ (r - m*x)*(x-a)) : score m r a ≤ score m r x := by
    unfold score
    linarith only [t,mul_nonneg h (sq_nonneg (x-a))]
  unfold choice
  split
  next k =>
    exact ⟨(abs_of_nonneg p).le,fun a q => work M (mul_nonneg (sub_nonneg.mpr k)
      (sub_nonneg.mpr (abs_le.mp q).2))⟩
  next k =>
    split
    next l =>
      refine ⟨by rw [abs_neg,abs_of_nonneg p],fun a q => work (-M) ?_⟩
      apply mul_nonneg_of_nonpos_of_nonpos
      · rw [mul_neg]
        exact sub_nonpos.mpr l
      · exact sub_nonpos.mpr (abs_le.mp q).1
    next l =>
      have b : 0 < m := h.lt_of_ne (by
        rintro rfl
        simp only [zero_mul,neg_zero] at k l
        linarith)
      refine ⟨abs_le.mpr ⟨(le_div_iff₀ b).mpr (by linarith),
        (div_le_iff₀ b).mpr (by linarith)⟩,fun a _ => work _ ?_⟩
      rw [mul_div_cancel₀ _ b.ne',sub_self,zero_mul]

theorem exact_value (p : 0 ≤ M) (h : 0 ≤ m) (e : r = m*a) (v : |a| ≤ M) :
    envelope M m r = m * (a*a) := by
  subst r
  rw [envelope,max_eq_left h]
  apply le_antisymm
  · unfold score
    linarith only [mul_nonneg h (sq_nonneg (a-choice M m (m*a)))]
  have t := (optimal (r := m*a) p h).2 a v
  unfold score at *
  linarith only [t]

theorem compare {m' r' : ℝ} (p : 0 ≤ M) (d : 0 ≤ δ)
    (b : |m-m'| ≤ δ) (c : |r-r'| ≤ δ) :
    envelope M m r - envelope M m' r' ≤ (M^2 + 2*M)*δ := by
  let x := choice M (max m 0) r
  have u : |x| ≤ M := (optimal p (le_max_right m 0)).1
  have t := (optimal (r := r') p (le_max_right m' 0)).2 x u
  have h : max m' 0 - max m 0 ≤ δ := by
    rw [sub_le_iff_le_add,max_le_iff]
    have v := le_max_left m 0
    have w := le_max_right m 0
    constructor <;> linarith [(abs_le.mp b).1]
  have j : (r-r') * x ≤ δ*M :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul c u (abs_nonneg _) d)
  have s : x^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u 2
  have k := (mul_le_mul_of_nonneg_right h (sq_nonneg x)).trans (mul_le_mul_of_nonneg_left s d)
  change score (max m 0) r x - score (max m' 0) r' _ ≤ _
  unfold score at t ⊢
  linarith only [j,k,t]

theorem stable {m' r' : ℝ} (p : 0 ≤ M) (d : 0 ≤ δ)
    (b : |m-m'| ≤ δ) (c : |r-r'| ≤ δ) :
    |envelope M m r - envelope M m' r'| ≤ (M^2 + 2*M)*δ := by
  have t := compare p d b c
  rw [abs_sub_comm] at b c
  exact abs_le.mpr ⟨by linarith only [compare p d b c],t⟩

end Theory.WallEnvelope
