import math.BMNBetheSeries

/-!
# Summing the antisymmetric conserved charges at opposite momenta
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real

/-- Half the momentum is x. T denotes λ/(8π²) and w the one-body frequency. -/
def scale (T x w : ℝ) := (w-1)/(2*T*sin x)

/-- The index j represents the charge of order j+1 in the AFS convention. -/
def charge (T x w : ℝ) (j : ℕ) := 2*sin (j*x)/j * scale T x w ^ j

def wedge (T x y w : ℝ) (m : ℕ) := (T/2)^(m+2) *
  (charge T x w (m+1) * charge T y w (m+2) -
    charge T x w (m+2) * charge T y w (m+1))

def extra (x w : ℝ) := -2*ratio w / sinc x * series x w

def dressing (x w : ℝ) := x*(w-1)*extra x w

variable {T x w : ℝ}

theorem reverse (T x y w : ℝ) (m : ℕ) : wedge T y x w m = -wedge T x y w m := by
  unfold wedge
  ring

theorem charge_sign (T x w : ℝ) (j : ℕ) :
    charge T (-x) w j = -(-1)^j * charge T x w j := by
  have s : scale T (-x) w = -scale T x w := by simp [scale,div_neg]
  rw [charge,charge,s,mul_neg,sin_neg,← neg_one_mul (scale T x w),mul_pow]
  ring

theorem sinc_identity (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem charge_formula (T x w : ℝ) {j : ℕ} (hj : 0 < j) :
    charge T x w j = 2*x*sinc (j*x)*scale T x w ^ j := by
  rw [charge,← sinc_identity]
  field_simp

theorem scale_square (ht : 0 < T) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+8*T*sin x^2) : T/2 * scale T x w ^ 2 = ratio w := by
  unfold scale ratio
  field_simp
  linear_combination (w-1)*e

theorem charge_product (ht : 0 < T) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+8*T*sin x^2) (j : ℕ) :
    (T/2)^(j+1) * (2*(-1)^j) * (2*x*scale T x w ^ j) *
      (2*x*scale T x w ^ (j+1)) = 2*(w-1)*x / sinc x * (-ratio w)^j := by
  have hx : x ≠ 0 := by rintro rfl; simp at hs
  rw [← scale_square ht hs hw e,← neg_one_mul (T/2 * scale T x w ^ 2),mul_pow,
    mul_pow (T/2),← pow_mul,mul_comm 2 j,pow_mul]
  have c : 4*T*x^2*scale T x w = 2*(w-1)*x / sinc x := by
    rw [scale,sinc_of_ne_zero hx]
    field_simp
    ring
  rw [← c]
  ring


theorem wedge_term (ht : 0 < T) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+8*T*sin x^2) (m : ℕ) :
    wedge T x (-x) w m = x*(w-1)*(-2*ratio w / sinc x)*term x w m := by
  let j := m+1
  change (T/2)^(j+1) * (charge T x w j * charge T (-x) w (j+1) -
    charge T x w (j+1) * charge T (-x) w j) = _
  rw [charge_sign,charge_sign,charge_formula T x w (j := j) (Nat.succ_pos m),
    charge_formula T x w (j := j+1) (Nat.succ_pos j)]
  calc
    _ = (T/2)^(j+1) * (2*(-1)^j) * (2*x*scale T x w ^ j) *
        (2*x*scale T x w ^ (j+1)) * sinc (j*x) * sinc ((j+1:ℕ)*x) := by ring
    _ = _ := by
      rw [charge_product ht hs hw e j,term]
      simp only [j,Nat.cast_add,Nat.cast_one,show (m:ℝ)+1+1=m+2 by ring,pow_succ]
      ring

theorem dressing_sum (ht : 0 < T) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+8*T*sin x^2) :
    HasSum (wedge T x (-x) w) (dressing x w) ∧
      HasSum (wedge T (-x) x w) (-dressing x w) := by
  have s : HasSum (wedge T x (-x) w) (dressing x w) := by
    rw [dressing,extra,← mul_assoc,show wedge T x (-x) w =
      (fun m => x*(w-1)*(-2*ratio w / sinc x)*term x w m) from
        funext (wedge_term ht hs hw e)]
    exact (series_sum x hw).mul_left _
  exact ⟨s,by rw [show wedge T (-x) x w = fun m => -wedge T x (-x) w m from
    funext (reverse T x (-x) w)]; exact s.neg⟩

end
end Theory.PlaneWave.Bethe
