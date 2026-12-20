import math.BMNBESAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sum and difference coordinates on an angular torus
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open intervalIntegral Function

variable {f : ℝ → ℝ} {a b : ℝ} {F : ℝ × ℝ → ℝ}

theorem mean_shift (hp : Periodic f b) (a : ℝ) :
    mean b (fun x => f (a+x)) = mean b f := by
  rw [mean,integral_comp_add_left,add_zero,hp.intervalIntegral_add_eq a 0,zero_add,mean]

theorem mean_reflect (f : ℝ → ℝ) (b : ℝ) : mean b (fun x => f (b-x)) = mean b f := by
  rw [mean,integral_comp_sub_left,sub_self,sub_zero,mean]

theorem mean_double (h : Continuous f) (hp : Periodic f b) :
    mean (2*b) f = mean b f := by
  have e := hp.intervalIntegral_add_eq_add 0 b (fun _ _ => h.intervalIntegrable _ _)
  rw [zero_add,← two_mul] at e
  rw [mean,e,mean]
  ring

theorem mean_cover (h : Continuous f) (hp : Periodic f b) :
    mean b (fun x => f (2*x)) = mean b f := by
  conv_rhs => rw [← mean_double h hp]
  rw [mean,integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),mul_zero,smul_eq_mul,mean]
  ring

theorem mean_odd (h : ∀ x, f (b-x) = -f x) : mean b f = 0 := by
  have q := mean_reflect f b
  simp only [h,mean,integral_neg,neg_div] at q
  unfold mean
  linarith

theorem square_double (h : Continuous F)
    (p : ∀ x y, F (x+b,y) = F (x,y)) (q : ∀ x y, F (x,y+b) = F (x,y)) :
    square (2*b) F = square b F := by
  have a (x : ℝ) : mean (2*b) (fun y => F (x,y)) = mean b (fun y => F (x,y)) :=
    mean_double (slice_cont h x) (q x)
  simp only [square,a]
  apply mean_double (slices h)
  intro x
  simp only [p]

theorem square_rotate (hb : 0 ≤ b) (h : Continuous F)
    (p : ∀ x y, F (x+b,y) = F (x,y)) (q : ∀ x y, F (x,y+b) = F (x,y)) :
    square b F = square b (fun t => F (t.1+t.2,t.1-t.2)) := by
  let G (t : ℝ × ℝ) := F (t.2,2*t.1-t.2)
  have hg : Continuous G := h.comp (by fun_prop)
  calc
    _ = square b (fun t => G (t.2,t.1)) := by
      unfold square
      apply congrArg (mean b)
      funext x
      have a : Periodic (fun y => F (x,-x+y)) b := by
        intro y
        dsimp only
        rw [← add_assoc,q]
      have c : Continuous (fun y => F (x,-x+y)) := h.comp (by fun_prop)
      rw [← mean_shift (f := fun y => F (x,y)) (q x) (-x),← mean_cover c a]
      simp only [G,sub_eq_neg_add]
    _ = square b G := (square_swap hb hg).symm
    _ = _ := by
      unfold square
      apply congrArg (mean b)
      funext x
      have a : Periodic (fun y => G (x,y)) b := by
        intro y
        dsimp only [G]
        rw [p,show 2*x-(y+b) = (2*x-y)-b by ring]
        exact (q y ((2*x-y)-b)).symm.trans (by rw [sub_add_cancel])
      rw [← mean_shift a x]
      simp only [G,show ∀ y, 2*x-(x+y)=x-y by intro; ring]

end
end Theory.PlaneWave.BES
