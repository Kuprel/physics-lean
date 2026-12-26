import Mathlib
import math.Irreducible

/-!
# Radial signals and the limiting proper distance to a comoving observer
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

/-- In proper time the flat metric gives -1 + a² (dr/dt)² along a
radial trajectory. The observer is at coordinate zero. -/
def Signal (a : ℝ → ℝ) (s t r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ x : ℝ → ℝ, x s = r ∧ x t = 0 ∧ ContinuousOn x (Icc s t) ∧
    ∀ u ∈ Ioo s t, DifferentiableAt ℝ x u ∧ (a u * deriv x u)^2 ≤ 1

def observable (a : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {r | ∃ t, s ≤ t ∧ Signal a s t r}

/-- The proper radius is evaluated at the time of emission. -/
def observerRadius (a : ℝ → ℝ) (s : ℝ) := a s * sSup (observable a s)

variable {a F : ℝ → ℝ} {s t : ℝ}

theorem on_interval (h : s ≤ t)
    (ha : ∀ u ∈ Icc s t, 0 < a u)
    (hc : ContinuousOn F (Icc s t))
    (hf : ∀ u ∈ Ioo s t, HasDerivAt F (1 / a u) u) :
    Signal a s t (F t - F s) ∧ ∀ r, Signal a s t r → r ≤ F t - F s := by
  have inside (u) (hu : u ∈ interior (Icc s t)) := hf u (by rwa [interior_Icc] at hu)
  have inc : MonotoneOn F (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      (fun u hu => (inside u hu).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(inside u hu).deriv]
    exact one_div_nonneg.mpr (ha u (interior_subset hu)).le
  constructor
  · refine ⟨sub_nonneg.mpr (inc (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h),
      fun u => F t - F u, rfl, sub_self _, continuousOn_const.sub hc, ?_⟩
    intro u hu
    have d := (hf u hu).const_sub (F t)
    refine ⟨d.differentiableAt, ?_⟩
    rw [d.deriv, mul_neg, mul_one_div_cancel (ha u (Ioo_subset_Icc_self hu)).ne']
    norm_num
  · rintro r ⟨_, x, xs, xt, cx, dx⟩
    have inc' : MonotoneOn (x + F) (Icc s t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cx.add hc) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact ((dx u hu).1.add (hf u hu).differentiableAt).differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        obtain ⟨d,hb⟩ := dx u hu
        rw [(d.hasDerivAt.add (hf u hu)).deriv]
        have hlow : -1 ≤ a u * deriv x u := by nlinarith
        have p := ha u (Ioo_subset_Icc_self hu)
        rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ p]
        nlinarith
    have e := inc' (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    simpa [xs,xt,le_sub_iff_add_le] using e
/-- Any primitive of the null speed with a finite limit determines
the least upper bound of the distances from which signals can arrive. -/
theorem limiting_distance {v : ℝ} (ha : ∀ u ∈ Ici s, 0 < a u)
    (hf : ∀ u ∈ Ici s, HasDerivAt F (1/a u) u) (hv : Tendsto F atTop (𝓝 v)) :
    IsLUB (observable a s) (v-F s) := by
  have ray (t : ℝ) (ht : s ≤ t) :=
    on_interval (a := a) (F := F) ht (fun u hu => ha u hu.1)
      (fun u hu => (hf u hu.1).continuousAt.continuousWithinAt) (fun u hu => hf u hu.1.le)
  refine ⟨?_,?_⟩
  · rintro r ⟨t,ht,hr⟩
    apply ((ray t ht).2 r hr).trans
    refine sub_le_sub ?_ le_rfl
    exact ge_of_tendsto hv (by
      filter_upwards [eventually_ge_atTop t] with b hb
      exact sub_nonneg.mp (on_interval (a := a) (F := F) hb
        (fun u hu => ha u (ht.trans hu.1))
        (fun u hu => (hf u (ht.trans hu.1)).continuousAt.continuousWithinAt)
        (fun u hu => hf u (ht.trans hu.1.le))).1.1)
  · intro b hb
    apply le_of_tendsto (hv.sub_const (F s))
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hb ⟨t,ht,(ray t ht).1⟩

theorem observable_nonempty (a : ℝ → ℝ) (t : ℝ) : (observable a t).Nonempty :=
  ⟨0,t,le_rfl,le_rfl,fun _ => 0,rfl,rfl,continuousOn_const,
    fun _ h => False.elim ((lt_irrefl t) (h.1.trans h.2))⟩


end
end Theory.FlatExpansion
