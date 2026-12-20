import math.EventInnerCone
import math.EventNearLaunch

/-!
# A local record cannot certify the inner light barrier

At radius six the local lapse, all derivatives and any local rule for
data are unchanged. The moving observer's optical threshold has squared
angular sine 3/(7+8c). This is a radial barrier comparison for smooth
profiles, without a vacuum equation on the intervening region.
-/

namespace Theory.EventGeometry.Orbital.Interior
noncomputable section
open Real Set
open scoped ContDiff

def Cap (f : ℝ → ℝ) (O : Observer) (s : ℝ) :=
  ∃ (u : Sky) (α : ℝ), α ∈ Ioo 0 (π/2) ∧ sin α ^ 2 = s ∧
    ∀ d, Pass f O d ↔ cos α ≤ u.dot d

variable {c : ℝ} (hc : 0 ≤ c)
include hc

theorem cap (O : Observer) :
    Cap (lapse c) O (fraction c / (1+(1-fraction c)*O.w^2)) := by
  let n := √(1+(edge c * O.w)^2)
  have a : 0 < n := sqrt_pos.mpr (by positivity)
  have b : n^2 = 1+(edge c * O.w)^2 := sq_sqrt (by positivity)
  let z := edge c * O.g / n
  have e : 0 < z := div_pos (mul_pos (edge_pos hc) O.pos) a
  have h : 1-z^2 = fraction c / n^2 := by
    rw [show z = edge c * O.g / n from rfl,div_pow,mul_pow,O.norm]
    field_simp
    rw [b,mul_pow,edge_sq hc]
    ring
  have k : z < 1 := by nlinarith [div_pos (bounds hc).1 (sq_pos_of_pos a)]
  have t : (1/n)^2 + (-(edge c * O.w)/n)^2 + 0^2 = 1 := by
    rw [div_pow,div_pow,neg_sq,one_pow,← add_div,← b,div_self (by positivity)]
    norm_num
  have r : cos (arccos z) = z := cos_arccos (by linarith) k.le
  refine ⟨⟨_,_,_,t⟩,arccos z,⟨arccos_pos.mpr k,arccos_lt_pi_div_two.mpr e⟩,?_,?_⟩
  · rw [sin_sq,r,h,b,mul_pow,edge_sq hc]
  · intro d
    rw [test hc,r]
    simp only [Observer.T,z,Sky.dot]
    field_simp
    constructor <;> intro u <;> linarith

theorem size :
    Cap (lapse c) hover (1/(2*(1+c))) ∧
    Cap (lapse c) innerOrbit.rider (3/(7+8*c)) := by
  constructor
  · simpa [hover,fraction] using cap hc hover
  · have k : innerOrbit.rider.w^2 = 1/3 := by
      change innerOrbit.w^2 = 1/3
      rw [Circle.w_sq]
      norm_num [innerOrbit]
    have h := cap hc innerOrbit.rider
    rw [k] at h
    convert h using 1
    rw [fraction]
    have u : 0 < 1 + (1-1/(2*(1+c)))*(1/3) := by
      have z := sub_pos.mpr (bounds hc).2
      unfold fraction at z
      positivity
    rw [div_eq_div_iff (by positivity) u.ne']
    field_simp
    ring

omit hc in
theorem alternatives {α : Type*} {read : (ℝ → ℝ) → α} (h : Local read) {v : ℝ}
    (hv : 0 < v) (l : v ≤ 3/7) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioi 2) ∧ (∀ x > 2, 0 < f x) ∧
      (∀ x ≥ 5, f x = Orbit.lapse 1 x) ∧ read f = read (Orbit.lapse 1) ∧
      Cap f innerOrbit.rider v := by
  let q := (3/v-7)/8
  have p : 0 ≤ q := by
    unfold q
    apply div_nonneg _ (by norm_num)
    rw [sub_nonneg,le_div_iff₀ hv]
    linarith
  refine ⟨lapse q,smooth q,fun _ => positive p,fun _ => outside q,same_data h _,?_⟩
  have e : 3/(7+8*q) = v := by
    have a : 0 < 7+8*q := by positivity
    rw [div_eq_iff a.ne']
    unfold q
    field_simp
    ring
  rw [← e]
  exact (size p).2

end
end Theory.EventGeometry.Orbital.Interior
