import math.OverlapDecay
import math.OverlapBandTest

/-!
# Every triple on the same exponential scale forces a spectral interval

The bounds apply uniformly to all fits inside the stated error bars.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

variable {a b c L : ℝ}

theorem window_eventually (d : ℕ) (A D U : ℝ)
    (h : 0 < a) (j : a < b) (k : b < c) (l : c < 1) (q : 0 < L) :
    ∀ᶠ T in atTop, ∀ F : ℝ → ℝ,
      F a ≤ U*decay (A+D*a) T →
      L*decay (A+D*b) T ≤ F b →
      F c ≤ U*decay (A+D*c) T →
      Certified F d (decay (A+D+2) T) (decay (D-1) T) := by
  let θ := (1-b)/(1-a)
  have x := k.trans l
  have z := sub_pos.mpr (j.trans x)
  have p : 0 ≤ θ := (div_pos (sub_pos.mpr x) z).le
  have s : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one z).mpr (by linarith))
  have r : 0 < L/3 := by positivity
  have ha : A+D*b < (-(D+1))*(a-b)+(A+D*a) := by linarith only [j]
  have hb : A+D*b < (-(D+1))*(1-b)+(A+D+2) := by linarith only [h,j]
  have hc : A+D*b < (-(D-1))*(c-b)+(A+D*c) := by linarith only [k]
  filter_upwards [smaller (θ*U) ha r,smaller ((1-θ)*d) hb r, smaller (1*U) hc r] with T u v w
  intro F m n o
  let X := decay (-(D+1)) T
  let H := decay (D-1) T
  have xx : 0 < X := exp_pos _
  have yy : 0 < H := exp_pos _
  refine ⟨a,b,c,X,θ,j,k,x,l.le,(h.trans j).ne',xx,yy,(exp_pos _).le,rfl,?_⟩
  have e : 1/H = decay (-(D-1)) T := by
    rw [one_div]
    unfold H decay
    rw [← Real.exp_neg]
    congr 1
    ring
  have i : θ*X^(a-b)*F a < L/3*decay (A+D*b) T := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (by positivity))
    unfold X
    rw [power_exp,mul_decay]
    exact u
  have f : (1-θ)*X^(1-b)*(d*decay (A+D+2) T) < L/3*decay (A+D*b) T := by
    unfold X
    rw [power_exp,mul_decay]
    exact v
  have g : (1/H)^(c-b)*F c < L/3*decay (A+D*b) T := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left o (by positivity))
    rw [e,power_exp,← one_mul (decay (_*_) T),mul_decay]
    exact w
  change _+_+(1/H)^(c-b)*F c < F b
  linarith only [i,f,g,n]

end
end Theory.OverlapDimension.Bands
