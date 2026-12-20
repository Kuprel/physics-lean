import math.FluxVariation
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A selection rule for a varying circular boundary

The complex moment of degree q transforms by the q-th power
of a rotation. A displacement of the center is a vector. For
q ≥ 2 there is no first-order response of that moment.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Topology

def Angular (f : ℂ → ℂ) (q : ℕ) := ∀ u : Circle, ∀ z : ℂ, f (u*z) = (u:ℂ)^q * f z

variable {f : ℂ → ℂ} {q : ℕ}

theorem orbit_root (q : ℕ) (u : 1 < q) :
    ∃ w : Circle, (w:ℂ)^q = 1 ∧ (w:ℂ) ≠ 1 := by
  have a := Complex.isPrimitiveRoot_exp q (by omega)
  let w := Circle.exp (2*Real.pi/q)
  have t : (w:ℂ) = Complex.exp (2*Real.pi*Complex.I / q) := by
    rw [Circle.coe_exp]
    push_cast
    rw [div_mul_eq_mul_div]
  exact ⟨w,by rw [t]; exact a.pow_eq_one,by rw [t]; exact a.ne_one u⟩

theorem rotate_disk (u : Circle) (g : ℂ → ℂ) :
    (∫ z : ℂ in ball 0 1, g (u*z)) = ∫ z : ℂ in ball 0 1, g z := by
  let R := rotation u
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    ((ball (0:ℂ) 1).indicator g))
  apply integral_congr_ae
  filter_upwards with z
  have t : R z ∈ ball (0:ℂ) 1 ↔ z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,R.norm_map,mem_ball,dist_zero_right]
  by_cases h : z ∈ ball (0:ℂ) 1
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (t.mpr h)]; rfl
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt t.mp h)]

theorem Angular.moving_rotate (a : Angular f q) (u : Circle) (p : ℂ) (s : ℝ) :
    moving f (u*p) s = (u:ℂ)^q * moving f p s := by
  unfold moving
  rw [← rotate_disk u (fun z => f (path (u*p) s z)),← integral_const_mul]
  have t (z : ℂ) : path (u*p) s (u*z) = u * path p s z := by
    simp only [path,shift,Complex.real_smul]
    ring
  simp_rw [t,a _ _]

theorem Angular.vanish (a : Angular f q) (h : 0 < q) (s : ℝ) : moving f 0 s = 0 := by
  obtain ⟨w,e,d⟩ := orbit_root (q+1) (by omega)
  have n : (w:ℂ)^q ≠ 1 := by intro t; rw [pow_succ,t,one_mul] at e; exact d e
  have t := a.moving_rotate w 0 s
  rw [mul_zero] at t
  exact (mul_eq_zero.mp (show ((w:ℂ)^q-1)*moving f 0 s = 0 by
    rw [sub_mul,one_mul,← t,sub_self])).resolve_left (sub_ne_zero.mpr n)

theorem Angular.initial (a : Angular f q) (h : 0 < q) (p : ℂ) : moving f p 0 = 0 := by
  simpa only [moving,path,shift,zero_div,zero_smul] using a.vanish h 0

def translation (f : ℂ → ℂ) (p : ℂ) :=
  ∫ z : ℂ in ball 0 1, fderiv ℝ f z p

theorem Angular.rate (a : Angular f q) (h : 0 < q) (hc : ContDiff ℝ 1 f) (p : ℂ) :
    HasDerivAt (moving f p) (translation f p) 0 := by
  have c := hc.continuous_fderiv (by simp)
  have t := moving_rate f hc p
  have z := (moving_rate f hc 0).unique ((hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    (.of_forall fun s => a.vanish h s))
  simp only [map_add,add_zero] at t z
  rw [integral_add (integrable_ball (c.clm_apply (show Continuous (fun z : ℂ => (1/2:ℝ) • z) by fun_prop)) _ _)
    (integrable_ball (c.clm_apply continuous_const) _ _),z,zero_add] at t
  exact t

theorem Angular.stationary (a : Angular f q) (h : 2 ≤ q) (hc : ContDiff ℝ 1 f) (p : ℂ) :
    HasDerivAt (moving f p) 0 0 := by
  obtain ⟨w,e,d⟩ := orbit_root q h
  let v := p / ((w:ℂ)-1)
  have s : w*v - v = p := by
    rw [← sub_one_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr d)]
  have u : moving f (w*v) = moving f v := by
    funext x
    rw [a.moving_rotate,e,one_mul]
  have b := a.rate (by omega) hc (w*v)
  rw [u] at b
  have g := b.unique (a.rate (by omega) hc v)
  have c := hc.continuous_fderiv (by simp)
  have t : translation f p = 0 := by
    rw [← s,translation]
    simp only [map_sub]
    rw [integral_sub (integrable_ball (c.clm_apply continuous_const) _ _)
      (integrable_ball (c.clm_apply continuous_const) _ _)]
    exact sub_eq_zero.mpr g
  rw [← t]
  exact a.rate (by omega) hc p

end
end Theory.Droplet.Flux
