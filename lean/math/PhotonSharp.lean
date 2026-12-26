import math.PhotonSmoothing

/-!
# Spatial cuts of photon tests

A measurable spatial mask may be arbitrarily irregular. We exhibit real
tests with a half-space jump. No continuous function agrees with the
jumping entry even up to a null set.
-/
namespace Theory.MaxwellReadings.Smearing
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology SpinFrame MaxwellModes Matrix Metric
open scoped ComplexConjugate

variable {f : Smearing}

/-- A criterion for a zero packet in terms of pointwise Fourier values. -/
theorem mode_zero_iff (h : Local f) (m : ∀ b, MemLp (response f b) 2 MaxwellPackets.μ) :
    mode m = 0 ↔ ∀ b, ∀ p ∈ chart, response f b p = 0 := by
  constructor
  · intro e b
    have a := (mode_value m b).symm
    rw [e] at a
    have z : response f b =ᵐ[MaxwellPackets.μ] (fun _ => (0 : ℂ)) :=
      a.trans (Lp.coeFn_zero ℂ 2 MaxwellPackets.μ)
    rw [chart_measure] at z
    have ho : IsOpen chart := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_Ioo
    let _ := point_haar
    exact fun _ hp => Measure.eqOn_open_of_ae_eq z ho (h.continuous_response b).continuousOn
      continuousOn_const hp
  · intro a
    apply PiLp.ext
    intro b
    apply Lp.ext
    refine (mode_value m b).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 MaxwellPackets.μ).symm)
    exact chart_ae.mono (fun p hp => a b p hp)

theorem field_zero_iff (h : Admissible f) :
    field h = 0 ↔ (∀ b, ∀ p ∈ chart, response f b p = 0) ∧
      (∀ b, ∀ p ∈ chart, response (adjoint f) b p = 0) := by
  rw [field, ← PacketLimit.zero, PacketLimit.faithful.eq_iff, ← mode_zero_iff h.toLocal h.positive,
    ← mode_zero_iff h.toLocal.adjoint h.negative]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

def cut (s : Set Four) (f : Smearing) : Smearing := fun b i j => s.indicator (f b i j)

theorem of_cut {s : Set Four} (meas : MeasurableSet s)
    (fixed : ∀ x (t : ℝ), x + t • time ∈ s ↔ x ∈ s)
    (h : ∀ b i j, ContDiff ℝ 3 (f b i j)) (hc : ∀ b i j, HasCompactSupport (f b i j)) :
    Admissible (cut s f) := by
  refine of_time (fun b i j =>
    (DirectionalDecay.of_contDiff time (h b i j) (hc b i j)).indicator meas fixed) ?_
  intro b i j
  apply HasCompactSupport.of_support_subset_isCompact (hc b i j).isCompact
  intro x hx
  apply subset_closure
  simp only [cut, Set.support_indicator] at hx
  exact hx.2

namespace Sharp

def window (a : Four) : ContDiffBump a := ⟨1/2, 1, by norm_num, by norm_num⟩

def half (a : Four) := {x : Four | a 1 ≤ x 1}

def smooth (a : Four) : Smearing := fun _ i j x =>
  if i = 0 ∧ j = 0 then (window a x : ℂ) else 0

def test (a : Four) : Smearing := cut (half a) (smooth a)

theorem measurable (a : Four) : MeasurableSet (half a) :=
  (isClosed_le continuous_const (continuous_apply 1)).measurableSet

theorem admissible (a : Four) : Admissible (test a) := by
  refine of_cut (measurable a) (fun x t => ?_) ?_ ?_
  · simp [half, time]
  · intro b i j
    unfold smooth
    by_cases e : i = 0 ∧ j = 0
    · simp only [ite_eq_left e]
      exact Complex.ofRealCLM.contDiff.comp (window a).contDiff
    · simp only [ite_eq_right e]
      exact contDiff_const
  · intro b i j
    apply HasCompactSupport.intro (window a).hasCompactSupport.isCompact
    intro x hx
    have e : window a x = 0 := by
      by_contra ne
      exact hx (subset_closure ne)
    simp [smooth, e]

theorem real (a : Four) : adjoint (test a) = test a := by
  funext b i j x
  simp [adjoint, test, cut, Set.indicator, smooth, apply_ite (starRingEnd ℂ)]

theorem corner (a x : Four) :
    test a true 0 0 x = ((half a).indicator (window a) x : ℝ) := by
  by_cases hx : x ∈ half a <;> simp [test, cut, smooth, hx]

theorem path (a : Four) (d : ℝ) :
    Tendsto (fun t : ℝ => a + t • (Pi.single 1 d : Four)) (𝓝[>] 0) (𝓝 a) := by
  have c : Continuous (fun t : ℝ => a + t • (Pi.single 1 d : Four)) := by fun_prop
  simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem no_continuous_version (a : Four) :
    ¬ ∃ g : Four → ℂ, Continuous g ∧ g =ᵐ[volume] test a true 0 0 := by
  rintro ⟨g, cg, eq⟩
  have left : EqOn g (fun _ => (0 : ℂ)) {x : Four | x 1 < a 1} := by
    have ho := isOpen_lt (show Continuous (fun x : Four => x 1) from continuous_apply 1)
      (continuous_const (y := a 1))
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho cg.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae eq, ae_restrict_mem ho.measurableSet] with x e hx
    rw [e, corner, Set.indicator_of_notMem (show x ∉ half a from not_le.mpr hx)]
    rfl
  have right : EqOn g (fun x => (window a x : ℂ)) {x : Four | a 1 < x 1} := by
    have ho := isOpen_lt (continuous_const (y := a 1))
      (show Continuous (fun x : Four => x 1) from continuous_apply 1)
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho cg.continuousOn
      (Complex.continuous_ofReal.comp (window a).continuous).continuousOn
    filter_upwards [ae_restrict_of_ae eq, ae_restrict_mem ho.measurableSet] with x e hx
    rw [e, corner, Set.indicator_of_mem (show x ∈ half a from le_of_lt hx)]
    rfl
  have z : g a = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ((cg.tendsto a).comp (path a (-1)))
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact left (by simp [show 0 < t from ht])
  have o : g a = (window a a : ℂ) := by
    refine tendsto_nhds_unique_of_eventuallyEq ((cg.tendsto a).comp (path a 1))
      (((Complex.continuous_ofReal.comp (window a).continuous).tendsto a).comp (path a 1)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact right (by simp [show 0 < t from ht])
  have e : window a a = 1 := (window a).one_of_mem_closedBall (mem_closedBall_self
    (window a).rIn_pos.le)
  simp [z,e] at o

end Sharp
end
end Theory.MaxwellReadings.Smearing
