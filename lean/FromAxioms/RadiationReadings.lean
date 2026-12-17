import FromAxioms.RadiationSheet
import FromAxioms.PhysicalSources

/-!
# Thermal clocks on a radiation beam

An operational limit on fractional changes between pairs of nearby
readings gives the derivative bounds. To choose the cut, use a measured
lower bound on the thermal frequency along the whole open segment.
The intensity may increase as well as decrease.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Real Set RadiationFluid SourceNode Matrix

namespace RadiationReadings

def tracking (f clock : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), |f (t+h) - f t| ≤ f t * (clock (t+h) - clock t)

theorem rate {f clock : ℝ → ℝ} {t ℏ a : ℝ} (hh : 0 < ℏ)
    (hf : DifferentiableAt ℝ f t) (hc : HasDerivAt clock (a / ℏ) t)
    (bound : tracking f clock t) : ℏ * |deriv f t| ≤ f t * a := by
  have lim := hf.hasDerivAt.tendsto_slope_zero_right.abs
  have read := hc.tendsto_slope_zero_right.const_mul (f t)
  rw [mul_comm,← le_div_iff₀ hh,mul_div_assoc]
  apply le_of_tendsto_of_tendsto lim read
  filter_upwards [bound,self_mem_nhdsWithin] with h test hp
  have pos : 0 < h := hp
  rw [smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),mul_left_comm (f t)]
  exact mul_le_mul_of_nonneg_left test (inv_pos.mpr pos).le

variable {P : Profile} {ℏ L : ℝ}

theorem frequency {t : ℝ} (diff : DifferentiableAt ℝ P.u t) :
    DifferentiableAt ℝ P.omega t := by
  have hu := hasDerivAt_pi.mp diff.hasDerivAt
  have he : P.omega = fun r => -(P.u r 0 + P.u r 1) := by
    funext r
    simp [Profile.omega, RadiationFluid.frequency, dotProduct, LightSheets.ray, Fin.sum_univ_four]
  rw [he]
  exact ((hu 0).fun_add (hu 1)).neg.differentiableAt

/-- The lower frequency bound fixes a usable cut even when the
temperature and bulk velocity are nonconstant. -/
theorem choose {w : ℝ} (hh : 0 < ℏ) (hw : 0 < w) (duration : ℏ < π * L * w)
    (warm : ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t)
    (rise : ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, P.energy t ≤ 2 * P.energy u) :
    ∃ c, Cut P ℏ L c := by
  let c := ℏ / (π*w)
  have hc : c ∈ Ioo 0 L := by
    refine ⟨div_pos hh (mul_pos pi_pos hw),(div_lt_iff₀ (mul_pos pi_pos hw)).mpr ?_⟩
    linarith
  refine ⟨c,hc,rise c hc,?_⟩
  calc
    ℏ = π * c * w := by unfold c; field_simp
    _ ≤ π * c * (P.temp c * P.omega c) :=
      mul_le_mul_of_nonneg_left (warm c hc) (mul_nonneg pi_pos.le hc.1.le)
    _ = _ := by ring

end RadiationReadings

open RadiationReadings

/-- A clock shared by the two measurements counts thermal time
along the beam. Each velocity reading is a future-directed unit
covector in the adapted orthonormal frame. -/
structure RadiationReadings.scan (P : Profile) (ℏ L : ℝ) : Prop where
  coefficient : 0 < P.a
  warm : ∀ t ∈ Icc 0 L, 0 < P.temp t
  unit : ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1
  future : ∀ t ∈ Icc 0 L, P.u t 0 < 0
  smooth : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t ∧ DifferentiableAt ℝ P.u t
  localClock : ∃ clock : ℝ → ℝ, ∀ t ∈ Ioo 0 L,
    HasDerivAt clock (P.temp t * P.omega t / ℏ) t ∧
    tracking P.temp clock t ∧ tracking P.omega clock t

/-- The global duration and intensity checks can be performed
independently of the local clock comparisons. -/
structure RadiationReadings.window (P : Profile) (ℏ L : ℝ) : Prop where
  duration : ∃ w : ℝ, 0 < w ∧ ℏ < π * L * w ∧ ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t
  intensity : ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, P.energy t ≤ 2 * P.energy u

namespace RadiationReadings
variable {P : Profile} {ℏ L : ℝ}

theorem radiation_profile (hh : 0 < ℏ) (h : scan P ℏ L) : P.Slow ℏ L := by
  obtain ⟨clock,read⟩ := h.localClock
  refine ⟨h.coefficient,h.warm,h.unit,h.future,fun t ht => (h.smooth t ht).1,
    fun t ht => (h.smooth t ht).2,?_,?_⟩
  · intro t ht
    obtain ⟨hc,htemp,_⟩ := read t ht
    exact (rate hh (h.smooth t (Ioo_subset_Icc_self ht)).1 hc htemp).trans_eq (by ring)
  · intro t ht
    obtain ⟨hc,_,hfreq⟩ := read t ht
    have d := frequency (P := P) (h.smooth t (Ioo_subset_Icc_self ht)).2
    exact (rate hh d hc hfreq).trans_eq (by ring)

theorem radiation_cut (hh : 0 < ℏ) (h : window P ℏ L) : ∃ c, Cut P ℏ L c := by
  obtain ⟨w,hw,hl,ht⟩ := h.duration
  exact choose hh hw hl ht h.intensity

theorem flux {G : ℝ} {O : Optics} (hh : 0 < ℏ) (hG : 0 < G)
    (h : scan P ℏ L) (b : window P ℏ L)
    (e : Propagation O L) (s : Sourced O P G L) :
    ∃ c, Cut P ℏ L c ∧ ((O.beam P).fromCut c).Conditions G ℏ (L-c) := by
  obtain ⟨c,hc⟩ := radiation_cut hh b
  exact ⟨c,hc,hc.conditions e s (radiation_profile hh h) hG hh⟩

end RadiationReadings
end
end FromAxioms
