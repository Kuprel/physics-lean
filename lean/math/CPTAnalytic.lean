import Mathlib
import math.Irreducible

/-! # Holomorphic uniqueness from a real open set of configurations -/
namespace Theory.CPT
open Complex Set Filter Topology Metric
noncomputable section

abbrev Point := Fin 4 → ℝ
abbrev Z := Fin 4 → ℂ
abbrev RealPoints (n : ℕ) := Fin n → Point
abbrev Points (n : ℕ) := Fin n → Z

variable {n : ℕ}

def embed (x : RealPoints n) : Points n := fun i j => x i j
def realPart (z : Points n) : RealPoints n := fun i j => (z i j).re
def imagPart (z : Points n) : RealPoints n := fun i j => (z i j).im

theorem real_line {f g : ℂ → ℂ} {S : Set ℂ} (hf : AnalyticOnNhd ℂ f S)
    (hg : AnalyticOnNhd ℂ g S) (hs : IsPreconnected S) (h0 : 0 ∈ S)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : EqOn f g S := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hs h0
    (ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently)

theorem unique {U : Set (Points n)} {V : Set (RealPoints n)} {x : RealPoints n}
    {f g : Points n → ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hv : IsOpen V) (hx : x ∈ V) (hi : embed x ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (h : ∀ y ∈ V, f (embed y) = g (embed y)) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hi)
  have ha : Continuous (realPart (n := n)) := by unfold realPart; fun_prop
  have hb : Continuous (fun z : Points n =>
      dist (embed (realPart z)) (embed x) + 2*‖embed (imagPart z)‖) := by
    unfold realPart imagPart embed
    fun_prop
  have hx' : realPart (embed x) ∈ V := by
    exact hx
  have hx'' : dist (embed (realPart (embed x))) (embed x) +
      2*‖embed (imagPart (embed x))‖ < r := by
    have e : embed (imagPart (embed x)) = 0 := by ext; simp [embed,imagPart]
    rw [e,show realPart (embed x) = x by ext; simp [embed,realPart]]
    simpa using hr
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hv.mem_nhds hx'),
    hb.continuousAt.eventually (gt_mem_nhds hx'')] with z hz hz'
  let line := fun t : ℂ => embed (realPart z) + t • embed (imagPart z)
  have hl : AnalyticOnNhd ℂ line (ball 0 2) := fun _ _ => by unfold line; fun_prop
  have hm : MapsTo line (ball 0 2) U := by
    intro t ht
    apply hsub
    rw [mem_ball, dist_eq_norm,show line t - embed x =
      (embed (realPart z) - embed x) + t • embed (imagPart z) by unfold line; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,← dist_eq_norm]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp ht).le (norm_nonneg _))) hz'
  have h0 : (0 : ℂ) ∈ ball 0 2 := by simp
  have e : EqOn (f ∘ line) (g ∘ line) (ball 0 2) := by
    refine real_line (hf.comp hl hm) (hg.comp hl hm) (convex_ball _ _).isPreconnected h0 ?_
    have c : Continuous fun t : ℝ => realPart z + t • imagPart z := by fun_prop
    have v : realPart z + (0:ℝ) • imagPart z ∈ V := by simpa using (show realPart z ∈ V from hz)
    filter_upwards [c.continuousAt.preimage_mem_nhds (hv.mem_nhds v)] with t ht
    have l : line t = embed (realPart z + t • imagPart z) := by
      ext i j
      simp [line,embed]
    simp only [Function.comp_apply,l]
    exact h _ ht
  have last := e (show I ∈ ball (0 : ℂ) 2 by simp)
  have k : line I = z := by
    ext i j
    simp [line,embed,realPart,imagPart,mul_comm I,re_add_im]
  simpa only [Function.comp_apply,k] using last

end
end Theory.CPT
