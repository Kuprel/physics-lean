import Mathlib
import math.Irreducible

/-!
# A supporting line for two hyperbolic cosines

For real 0 < a < b the curve (cosh(a t), cosh(b t)) has increasing
slope for t > 0. The resulting linear inequality holds on the whole
real line.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t x y : ℝ}

def wronskian (a b t : ℝ) :=
  b*cosh (b*t)*sinh (a*t) - a*cosh (a*t)*sinh (b*t)

theorem velocity (a t : ℝ) : HasDerivAt (fun x => a*x) a t := by
  simpa using (hasDerivAt_id' t).const_mul a

theorem wronskian_deriv (a b t : ℝ) :
    HasDerivAt (wronskian a b) ((b^2-a^2)*sinh (a*t)*sinh (b*t)) t := by
  convert! ((((velocity b t).cosh.const_mul b).mul (velocity a t).sinh).sub
    (((velocity a t).cosh.const_mul a).mul (velocity b t).sinh)) using 1
  ring

theorem increasing (p : 0 < a) (q : a < b) :
    MonotoneOn (wronskian a b) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => (b^2-a^2)*sinh (a*t)*sinh (b*t)) (convex_Ici _)
    (fun _ _ => (wronskian_deriv _ _ _).continuousAt.continuousWithinAt)
    (fun _ _ => (wronskian_deriv _ _ _).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro t (u : 0 < t)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p.le q.le _))
    (sinh_nonneg_iff.mpr (mul_pos p u).le)) (sinh_nonneg_iff.mpr (mul_pos (p.trans q) u).le)

theorem ratio_increases (p : 0 < a) (q : a < b) :
    MonotoneOn (fun t => sinh (b*t) / sinh (a*t)) (Ioi 0) := by
  have deriv (t : ℝ) (u : 0 < t) :
      HasDerivAt (fun z => sinh (b*z) / sinh (a*z)) (wronskian a b t / sinh (a*t)^2) t := by
    convert! ((velocity b t).sinh.div (velocity a t).sinh
      (sinh_pos_iff.mpr (mul_pos p u)).ne') using 1
    unfold wronskian
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => wronskian a b t / sinh (a*t)^2) (convex_Ioi _)
    (fun _ u => (deriv _ u).continuousAt.continuousWithinAt) ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ u => (deriv _ u).hasDerivWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro t (u : 0 < t)
  apply div_nonneg _ (sq_nonneg _)
  simpa [wronskian] using increasing p q (mem_Ici.mpr le_rfl) (mem_Ici.mpr u.le) u.le

def slope (a b t : ℝ) := b*sinh (b*t)/(a*sinh (a*t))
def defect (a b t x : ℝ) := cosh (b*x) - slope a b t * cosh (a*x)

theorem slope_pos (p : 0 < a) (q : a < b) (r : 0 < t) : 0 < slope a b t :=
  div_pos (mul_pos (p.trans q) (sinh_pos_iff.mpr (mul_pos (p.trans q) r)))
    (mul_pos p (sinh_pos_iff.mpr (mul_pos p r)))

theorem change (a b t x : ℝ) :
    HasDerivAt (defect a b t) (b*sinh (b*x)-slope a b t*(a*sinh (a*x))) x := by
  convert! (velocity b x).cosh.sub ((velocity a x).cosh.const_mul (slope a b t)) using 1
  ring

theorem slope_mono (p : 0 < a) (q : a < b) : MonotoneOn (slope a b) (Ioi 0) := by
  intro x hx y hy u
  have k := mul_le_mul_of_nonneg_left (ratio_increases p q hx hy u) (div_pos (p.trans q) p).le
  simpa only [slope,div_mul_div_comm] using k

theorem minimum (p : 0 < a) (q : a < b) (r : 0 < t) (u : 0 ≤ x) :
    defect a b t t ≤ defect a b t x := by
  rcases le_total x t with h|h
  · have v : AntitoneOn (defect a b t) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f':=fun z => b*sinh (b*z)-slope a b t*(a*sinh (a*z))) (convex_Icc _ _)
        (fun _ _ => (change _ _ _ _).continuousAt.continuousWithinAt)
        (fun _ _ => (change _ _ _ _).hasDerivWithinAt) ?_
      rw [interior_Icc]
      intro z hz
      exact sub_nonpos.mpr ((div_le_iff₀ (mul_pos p (sinh_pos_iff.mpr
        (mul_pos p hz.1)))).mp (slope_mono p q hz.1 r hz.2.le))
    exact v ⟨u,h⟩ ⟨r.le,le_rfl⟩ h
  have v : MonotoneOn (defect a b t) (Ici t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f':=fun z => b*sinh (b*z)-slope a b t*(a*sinh (a*z))) (convex_Ici _)
      (fun _ _ => (change _ _ _ _).continuousAt.continuousWithinAt)
      (fun _ _ => (change _ _ _ _).hasDerivWithinAt) ?_
    rw [interior_Ici]
    intro z (hz : t < z)
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos p (sinh_pos_iff.mpr
      (mul_pos p (r.trans hz))))).mp (slope_mono p q r (r.trans hz) hz.le))
  exact v (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem tangent (p : 0 < a) (q : a < b) (r : 0 < t) (x : ℝ) :
    cosh (b*t) + slope a b t * (cosh (a*x) - cosh (a*t)) ≤ cosh (b*x) := by
  have h := minimum p q r (abs_nonneg x)
  unfold defect at h
  rcases le_total 0 x with u|u
  · rw [abs_of_nonneg u] at h
    linarith only [h]
  rw [abs_of_nonpos u,mul_neg,mul_neg,cosh_neg,cosh_neg] at h
  linarith only [h]

end
end Theory.SymmetricMoments
