import math.HorizonCriterion

/-!
# The particle horizon from signals starting after the big bang
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

/-- Distances from which a signal emitted in D has arrived at time t. -/
def arrivals (D : Set ℝ) (a : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {r | ∃ s ∈ D, s ≤ t ∧ Signal a s t r}

def ParticleHorizon (D : Set ℝ) (a : ℝ → ℝ) (t : ℝ) := BddAbove (arrivals D a t)

variable {a : ℝ → ℝ} {t : ℝ}

theorem particle_iff (ht : 0 < t) (ha : ∀ u ∈ Ioi (0:ℝ), 0 < a u)
    (hc : ContinuousOn a (Ioi 0)) :
    ParticleHorizon (Ioi 0) a t ↔ IntegrableOn (nullSpeed a) (Ioc 0 t) := by
  have cf : ContinuousOn (nullSpeed a) (Ioi 0) :=
    continuousOn_const.div hc fun u hu => (ha u hu).ne'
  have past (s : ℝ) (hs : 0 < s) (hst : s ≤ t) :=
    finite_light hst (fun u hu => ha u (hs.trans_le hu.1))
      (hc.mono fun u hu => hs.trans_le hu.1)
  constructor
  · rintro ⟨B,hB⟩
    -- Extend the lower endpoint on the unused half-line for the filter limit.
    let y := fun s : ℝ => if 0 < s then s else t
    have pos (s) : 0 < y s := by unfold y; split <;> assumption
    have e : id =ᶠ[𝓝[>] (0:ℝ)] y := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left (mem_Ioi.mp hs)).symm
    have lim : Tendsto y (𝓝[>] 0) (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' e
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := B) ?_ lim ?_
    · intro s
      exact ((cf.mono (show Icc (y s) t ⊆ Ioi 0 from fun u hu =>
        (pos s).trans_le hu.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    filter_upwards [lim.eventually (gt_mem_nhds ht)] with s hs
    have hst := (show y s < t from hs).le
    have he : EqOn (fun x => ‖nullSpeed a x‖) (nullSpeed a) (Ioc (y s) t) :=
      fun u hu => norm_of_nonneg (null_pos (ha u ((pos s).trans hu.1))).le
    rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le hst]
    exact hB ⟨y s,pos s,hst,(past (y s) (pos s) hst).1⟩
  · intro hi
    refine ⟨∫ x in Ioc 0 t, nullSpeed a x,?_⟩
    rintro r ⟨s,hs,hst,hr⟩
    apply ((past s hs hst).2 r hr).trans
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_mono_set hi ?_ (ae_of_all _ fun _ hu =>
      ⟨(mem_Ioi.mp hs).trans hu.1,hu.2⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (null_pos (ha u hu.1)).le

/-- On an eternally expanding branch any finite distance is reachable:
take a comoving speed fixed by the scale factor at reception. -/
theorem past_unbounded (hp : ∀ u, 0 < a u) (hm : Monotone a) (t : ℝ) :
    ¬ ParticleHorizon univ a t := by
  rintro ⟨b,hb⟩
  let r := |b|+1
  let s := t - r*a t
  have ht := hp t
  have hr : 0 < r := by unfold r; positivity
  have h : Signal a s t r := by
    refine ⟨hr.le,fun u => (t-u)/a t,?_,by simp,by fun_prop,?_⟩
    · unfold s
      field_simp
      ring
    intro u hu
    have d := ((hasDerivAt_id' u).const_sub t).div_const (a t)
    refine ⟨d.differentiableAt,?_⟩
    rw [d.deriv,mul_div_assoc',mul_neg,mul_one,neg_div,neg_sq]
    exact pow_le_one₀ (div_nonneg (hp u).le ht.le) ((div_le_one ht).mpr (hm hu.2.le))
  have ht' : s ≤ t := sub_le_self _ (mul_nonneg hr.le ht.le)
  exact (not_le.mpr (show b < r by unfold r; linarith [le_abs_self b]))
    (hb ⟨s,mem_univ _,ht',h⟩)

end
end Theory.FlatExpansion
