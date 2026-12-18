import math.RadialSignals

/-!
# Conformal time and accessibility of the comoving observer
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

/-- Comoving distances reached in finite time have a finite upper bound. -/
def FutureHorizon (a : ℝ → ℝ) (s : ℝ) := BddAbove (observable a s)

def nullSpeed (a : ℝ → ℝ) (t : ℝ) := 1 / a t

variable {a : ℝ → ℝ} {s t : ℝ}

/-- The conformal time elapsed is the sharp bound for all causal signals.
This uses only continuity and positivity on the compact time interval. -/
theorem finite_light (h : s ≤ t) (hp : ∀ u ∈ Icc s t, 0 < a u)
    (hc : ContinuousOn a (Icc s t)) :
    Signal a s t (∫ u in s..t, nullSpeed a u) ∧
    ∀ r, Signal a s t r → r ≤ ∫ u in s..t, nullSpeed a u := by
  have cf : ContinuousOn (nullSpeed a) (Icc s t) :=
    continuousOn_const.div hc fun u hu => (hp u hu).ne'
  have ci : ContinuousOn (nullSpeed a) (Ioo s t) := cf.mono Ioo_subset_Icc_self
  have c : ContinuousOn (fun v => ∫ u in s..v, nullSpeed a u) (Icc s t) := by
    rw [← uIcc_of_le h] at cf ⊢
    exact intervalIntegral.continuousOn_primitive_interval (cf.integrableOn_compact isCompact_uIcc)
  have d (v) (hv : v ∈ Ioo s t) :
      HasDerivAt (fun w => ∫ u in s..w, nullSpeed a u) (1 / a v) v :=
    intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hv.1.le
        (cf.mono (Icc_subset_Icc_right hv.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ci v hv)
      (ci.continuousAt (isOpen_Ioo.mem_nhds hv))
  simpa using on_interval h hp c d

theorem null_pos (h : 0 < a t) : 0 < nullSpeed a t := one_div_pos.mpr h

theorem ray_bound (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s))
    (h : s ≤ t) :
    (∫ u in s..t, nullSpeed a u) ∈ observable a s ∧
    ∀ r, Signal a s t r → r ≤ ∫ u in s..t, nullSpeed a u := by
  have b := finite_light h (fun u hu => hp u hu.1) (hc.mono Icc_subset_Ici_self)
  exact ⟨⟨t,h,b.1⟩,b.2⟩

theorem future_lub (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s))
    (hi : IntegrableOn (nullSpeed a) (Ioi s)) :
    IsLUB (observable a s) (∫ u in Ioi s, nullSpeed a u) := by
  constructor
  · rintro r ⟨t,ht,hs⟩
    refine ((ray_bound hp hc ht).2 r hs).trans ?_
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hi ?_ (ae_of_all _ fun _ hx => hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (null_pos (hp u (mem_Ioi.mp hu).le)).le
  · intro b hb
    apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi s hi tendsto_id)
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hb (ray_bound hp hc ht).1

theorem future_iff (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s)) :
    FutureHorizon a s ↔ IntegrableOn (nullSpeed a) (Ioi s) := by
  refine ⟨?_,fun hi => (future_lub hp hc hi).bddAbove⟩
  rintro ⟨B,hB⟩
  have cf : ContinuousOn (nullSpeed a) (Ici s) :=
    continuousOn_const.div hc fun u hu => (hp u hu).ne'
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B s (b := id) (l := atTop)
    (fun t => ((cf.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self) tendsto_id
  filter_upwards [eventually_ge_atTop s] with t ht
  have e : EqOn (fun u => ‖nullSpeed a u‖) (nullSpeed a) (uIcc s t) := by
    rw [uIcc_of_le ht]
    exact fun u hu => Real.norm_of_nonneg (null_pos (hp u hu.1)).le
  rw [id, intervalIntegral.integral_congr e]
  exact hB (ray_bound hp hc ht).1

theorem future_radius (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s))
    (h : FutureHorizon a s) :
    observerRadius a s = a s * ∫ u in Ioi s, nullSpeed a u := by
  rw [observerRadius, (future_lub hp hc ((future_iff hp hc).mp h)).csSup_eq
    (observable_nonempty a s)]

theorem future_convergence (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s)) :
    FutureHorizon a s ↔ ∃ R, Tendsto (fun t => ∫ u in s..t, nullSpeed a u) atTop (𝓝 R) := by
  refine ⟨fun h => ⟨_,intervalIntegral_tendsto_integral_Ioi s ((future_iff hp hc).mp h)
    tendsto_id⟩, ?_⟩
  rintro ⟨R,hR⟩
  refine ⟨R,?_⟩
  rintro r ⟨t,ht,hr⟩
  apply ge_of_tendsto hR
  filter_upwards [eventually_ge_atTop t] with v hv
  have cf : ContinuousOn (nullSpeed a) (Ici s) :=
    continuousOn_const.div hc fun u hu => (hp u hu).ne'
  have hst := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht
    (cf.mono Icc_subset_Ici_self)
  have htv := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hv
    (cf.mono fun u hu => ht.trans hu.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hst htv]
  exact ((ray_bound hp hc ht).2 r hr).trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hv fun u hu => (null_pos (hp u (ht.trans hu.1))).le))

/-- The limiting sphere is not attained at any finite reception time. -/
theorem observable_interval (hp : ∀ u ∈ Ici s, 0 < a u) (hc : ContinuousOn a (Ici s))
    (hi : IntegrableOn (nullSpeed a) (Ioi s)) :
    observable a s = Ico 0 (∫ u in Ioi s, nullSpeed a u) := by
  have lub := future_lub hp hc hi
  have cf : ContinuousOn (nullSpeed a) (Ici s) :=
    continuousOn_const.div hc fun u hu => (hp u hu).ne'
  ext r
  constructor
  · rintro ⟨t,ht,hr⟩
    let v := t + 1
    have hv : t < v := lt_add_one _
    have ct : ContinuousOn (nullSpeed a) (Icc t v) :=
      cf.mono fun _ hu => ht.trans hu.1
    have pos : 0 < ∫ u in t..v, nullSpeed a u := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hv
        (continuousOn_const (c := (0:ℝ))) ct
        (fun u hu => (null_pos (hp u (ht.trans hu.1.le))).le)
        ⟨t,left_mem_Icc.mpr hv.le,null_pos (hp t ht)⟩
    refine ⟨hr.1,lt_of_lt_of_le ?_ (lub.1 (ray_bound hp hc (ht.trans hv.le)).1)⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable_of_Icc ht (cf.mono Icc_subset_Ici_self))
      (ct.intervalIntegrable_of_Icc hv.le)]
    exact lt_of_le_of_lt ((ray_bound hp hc ht).2 r hr) (lt_add_of_pos_right _ pos)
  · rintro ⟨hr,hl⟩
    obtain ⟨x,⟨t,ht,hs⟩,hxr,_⟩ := lub.exists_between hl
    have h : ContinuousOn (fun v => ∫ u in s..v, nullSpeed a u) (Icc s t) := by
      rw [← uIcc_of_le ht]
      exact intervalIntegral.continuousOn_primitive_interval
        ((cf.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).integrableOn_compact
          isCompact_uIcc)
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc ht h
      (show r ∈ Icc _ _ from ⟨by simpa using hr, hxr.le.trans ((ray_bound hp hc ht).2 x hs)⟩)
    rw [← e]
    exact (ray_bound hp hc hv.1).1


end
end Theory.FlatExpansion
