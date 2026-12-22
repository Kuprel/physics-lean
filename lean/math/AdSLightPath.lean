import math.AdSDelayEstimate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Ingoing light curves through prescribed spheres

Extend the radial speed as a bounded Lipschitz function of the
radius by clamping outside the annulus. Use a larger time interval
in the existence theorem to get ordinary derivatives at both ends.
On the portion in the annulus the equation is the original null ODE.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real
open scoped NNReal

def clampRadius (x y : ℝ) := max x (min y (2*x))

theorem clamp_range {x : ℝ} (l : 0 < x) (y : ℝ) : clampRadius x y ∈ Icc x (2*x) :=
  ⟨le_max_left _ _,max_le (by linarith only [l]) (min_le_right _ _)⟩

theorem clamp_eq {x y : ℝ} (p : y ∈ Icc x (2*x)) : clampRadius x y = y := by
  rw [clampRadius,min_eq_left p.2,max_eq_right p.1]

theorem clamp_lipschitz (x : ℝ) : LipschitzWith 1 (clampRadius x) :=
  (LipschitzWith.id.min_const _).const_max _

def incoming (s : Evolution) (x t y : ℝ) := -s.speed (t,clampRadius x y)

variable {T x : ℝ}

theorem incoming_bounds (s : Evolution) (l : 0 < x) (T : ℝ) :
    ∃ K L : ℝ≥0, ∀ t ∈ Icc (-1:ℝ) (T+1), LipschitzWith K (incoming s x t) ∧
      ∀ y, ‖incoming s x t y‖ ≤ L := by
  have c : IsCompact (Icc (-1:ℝ) (T+1) ×ˢ Icc x (2*x)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact c
    ((smooth_speed s).of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨L,w⟩ := c.exists_bound_of_continuousOn (smooth_speed s).continuous.continuousOn
  refine ⟨K,⟨max L 0,le_max_right _ _⟩,fun t p => ⟨?_,fun y => ?_⟩⟩
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    unfold incoming
    rw [dist_neg_neg]
    have a := h.dist_le_mul (t,clampRadius x y) ⟨p,clamp_range l y⟩
      (t,clampRadius x z) ⟨p,clamp_range l z⟩
    apply a.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have v := (clamp_lipschitz x).dist_le_mul y z
    simp only [NNReal.coe_one,one_mul] at v
    rw [Prod.dist_eq]
    exact max_le (by simp) v
  rw [incoming,norm_neg]
  exact (w (t,clampRadius x y) ⟨p,clamp_range l y⟩).trans (le_max_left _ _)

theorem incoming_path (s : Evolution) (l : 0 < x) (u : 0 ≤ T) :
    ∃ r : ℝ → ℝ, r T = x ∧ ∀ t ∈ Icc (0:ℝ) T, HasDerivAt r (incoming s x t (r t)) t := by
  let t₀ : Icc (-1:ℝ) (T+1) := ⟨T,by constructor <;> linarith⟩
  obtain ⟨K,L,h⟩ := incoming_bounds s l T
  let a : ℝ≥0 := ⟨(L:ℝ)*(T+1),by positivity⟩
  have c : IsPicardLindelof (incoming s x) t₀ x a 0 L K := by
    constructor
    · exact fun t p => (h t p).1.lipschitzOnWith
    · exact fun _ _ => ((smooth_speed s).continuous.comp (continuous_id.prodMk
        continuous_const)).neg.continuousOn
    · exact fun t p y _ => (h t p).2 y
    change (L:ℝ)*max (T+1-T) (T- -1) ≤ (L:ℝ)*(T+1) - ↑(0:ℝ≥0)
    rw [NNReal.coe_zero,sub_zero,sub_neg_eq_add,max_eq_right (by linarith only [u])]
  obtain ⟨r,p,q⟩ := c.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨r,p,fun t ht => ?_⟩
  have v : t ∈ Ioo (-1:ℝ) (T+1) := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact (q _ (Ioo_subset_Icc_self v)).hasDerivAt (Icc_mem_nhds v.1 v.2)

end
end Theory.AdSConcentration
