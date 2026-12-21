import math.PhotonStatisticsStrict
import math.DropletThreeLevels

/-!
# Matching any three strictly ordered ratios by a Poisson mixture

The three indices can be unevenly spaced. Only their common
transition order has to be fixed.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open Droplet.MomentFit
variable {X Y Z : ℝ} {m p r q : ℕ}

def firstThree (m p r q : ℕ) (X Y Z : ℝ) :=
  ∃ (P : ℕ → ℝ) (g : ℝ), mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ 0 < g ∧
    g * (data P (m+q) / data P m) = X ∧
    g * (data P (m+p+q) / data P (m+p)) = Y ∧
    g * (data P (m+p+r+q) / data P (m+p+r)) = Z

theorem three (u : 0 < X) (h : X < Y) (t : Y < Z)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) : firstThree m p r q X Y Z := by
  obtain ⟨z,a,b,j,k,l,w,c,o⟩ := two_weights u h (div_pos (sub_pos.mpr t) (sub_pos.mpr h)) d e f
  let g := Y*((b+a)/(z^q*b+a))
  have vg := u.trans h
  have pg : 0 < g := by unfold g; positivity
  have m₁ : g*((z^q*b+z^p*a)/(b+z^p*a)) = X := by
    unfold g
    unfold balance at c
    field_simp
    linarith only [c]
  have m₂ : g*((z^q*b+a)/(b+a)) = Y := by
    unfold g
    field_simp
  have m₃ := endpoint (pow_pos j p) (pow_pos j r) (pow_lt_one₀ j.le k d.ne') l w h m₁ m₂ o
  obtain ⟨α,K,ha,hb,hk,v,o⟩ := adjusted j zero_lt_one w (show 0 < z^(m+p)*a by positivity)
  refine ⟨_,g,⟨_,source_prob _ _ ha.le hb.le,source_support j.le zero_le_one _,rfl⟩,
    v,?_,pg,?_,?_,?_⟩
  · have hh := ((poisson_sum z).mul_left α).add ((poisson_sum 1).mul_left (1-α))
    rw [show α*1+(1-α)*1 = 1 by ring] at hh
    exact hh.congr_fun fun n => source_counts _ _ ha.le hb.le n
  · rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₁]
    simp only [one_pow,mul_one,pow_add]
    field_simp
  · rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₂]
    simp only [one_pow,mul_one,pow_add]
    field_simp
  rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₃]
  simp only [one_pow,mul_one,pow_add]
  field_simp

theorem any_three {P : ℕ → ℝ} (j : ∀ n, 0 < P n) (i : strict P)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) :
    firstThree m p r q (data P (m+q)/data P m) (data P (m+p+q)/data P (m+p))
      (data P (m+p+r+q)/data P (m+p+r)) := by
  have h := increasing j i f
  have o (n) : 0 < data P n := mul_pos (by positivity) (j n)
  exact three (div_pos (o _) (o _)) (h (show m < m+p by omega))
    (h (show m+p < m+p+r by omega)) d e f m

end
end Theory.PhotonStatistics
