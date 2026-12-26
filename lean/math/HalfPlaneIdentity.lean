import Mathlib
import math.Irreducible

/-!
# Uniqueness from a continuous zero boundary on a line

Extend by zero through the real axis. Every rectangle splits along
that axis into two rectangles with holomorphic interior. Morera's
theorem and the identity principle now force the extension to vanish.
There is no boundedness assumption at infinity.
-/
namespace Theory.HalfPlaneIdentity
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex MeasureTheory

def above := {z : ℂ | 0 < z.im}

theorem upper_open : IsOpen above := isOpen_lt continuous_const continuous_im

def pad (f : ℂ → ℂ) (z : ℂ) := if 0 < z.im then f z else 0

variable {f : ℂ → ℂ}

theorem agrees {z : ℂ} (h : 0 < z.im) : pad f =ᶠ[𝓝 z] f :=
  (upper_open.eventually_mem h).mono fun _ w => ite_eq_left w

theorem off {z : ℂ} (h : z.im < 0) : pad f =ᶠ[𝓝 z] fun _ => 0 :=
  ((isOpen_lt continuous_im continuous_const).eventually_mem h).mono
    fun _ w => ite_eq_right (not_lt.mpr (le_of_lt w))

theorem pastes (d : DifferentiableOn ℂ f above)
    (b : ∀ z : ℂ, z.im = 0 → Tendsto f (𝓝[above] z) (𝓝 0)) :
    Continuous (pad f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases lt_trichotomy 0 z.im with h|h|h
  · exact (d.continuousOn.continuousAt (upper_open.mem_nhds h)).congr (agrees h).symm
  · have a : pad f z = 0 := ite_eq_right (not_lt.mpr h.ge)
    have l : ContinuousWithinAt (pad f) above z := by
      rw [ContinuousWithinAt,a]
      apply (b z h.symm).congr'
      filter_upwards [self_mem_nhdsWithin] with w hw using (ite_eq_left (show 0 < w.im from hw)).symm
    have r : ContinuousWithinAt (pad f) aboveᶜ z := by
      rw [ContinuousWithinAt,a]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw using (ite_eq_right (show ¬ 0 < w.im from hw)).symm
    simpa only [union_compl_self,continuousWithinAt_univ] using l.union r
  exact continuousAt_const.congr (off h).symm

theorem side (d : DifferentiableOn ℂ f above) (c : Continuous (pad f)) (a b r : ℝ) :
    (∫ x : ℝ in a..b, pad f (x + r * I)) =
      I • (∫ y : ℝ in 0..r, pad f (b + y * I)) -
      I • (∫ y : ℝ in 0..r, pad f (a + y * I)) := by
  have e : ∀ x : ℝ, pad f x = 0 := fun _ => ite_eq_right (lt_irrefl 0)
  have q := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (pad f) (a:ℂ) ⟨b,r⟩ c.continuousOn (by
      intro z hz
      have v : z.im ∈ Ioo (min 0 r) (max 0 r) := hz.2
      rcases le_total 0 r with k|k
      · have u : 0 < z.im := by simpa [min_eq_left k] using v.1
        exact ((d.differentiableAt (upper_open.mem_nhds u)).congr_of_eventuallyEq
          (agrees u)).differentiableWithinAt
      have u : z.im < 0 := by simpa [max_eq_left k] using v.2
      exact ((differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
        (off u)).differentiableWithinAt)
  simp only [ofReal_re,ofReal_im,ofReal_zero,zero_mul,add_zero,e,
    intervalIntegral.integral_zero,zero_sub] at q
  linear_combination -q

theorem conservative (d : DifferentiableOn ℂ f above) (c : Continuous (pad f)) :
    IsConservativeOn (pad f) univ := by
  intro z w _
  have i (x u v : ℝ) : IntervalIntegrable (fun y : ℝ => pad f (x + y * I)) volume u v :=
    (c.comp (by fun_prop : Continuous fun y : ℝ => (x:ℂ) + y * I)).intervalIntegrable _ _
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq,side d c,side d c,
    ← intervalIntegral.integral_add_adjacent_intervals (i w.re 0 z.im) (i w.re z.im w.im),
    ← intervalIntegral.integral_add_adjacent_intervals (i z.re 0 z.im) (i z.re z.im w.im),
    smul_add,smul_add]
  abel

theorem unique (d : DifferentiableOn ℂ f above)
    (b : ∀ z : ℂ, z.im = 0 → Tendsto f (𝓝[above] z) (𝓝 0)) :
    EqOn f (fun _ => 0) above := by
  have c := pastes d b
  have k := ((conservative d c).isExactOn_univ c).differentiableOn isOpen_univ
  have a : pad f = fun _ => 0 := (k.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    analyticOnNhd_const (off (z := -I) (by simp))
  intro z hz
  exact (ite_eq_left (show 0 < z.im from hz) : pad f z = f z).symm.trans (congrFun a z)

end
end Theory.HalfPlaneIdentity
