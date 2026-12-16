import FromAxioms.PhysicalConsequences
import FromAxioms.GasLightSheet
import FromAxioms.AreaCapacity

/-!
# Local flux estimates and the operational capture test

A finite-increment inequality yields the pointwise rate. In the gas
model the spectral floor can be obtained from A22. For a finite code
alphabet it suffices to realize a single transfer for the largest code.
-/
namespace FromAxioms.FluxCalibration
noncomputable section
open Set Filter Topology SourceNode LightSheets

/-- Compare measured increments with a possibly resolution-dependent
budget. A budget continuous at zero need not be constant. -/
theorem derivative_bound {f : ℝ → ℝ} {d x b : ℝ} (der : HasDerivAt f d x)
    (budget : ℝ → ℝ) (lim : Tendsto budget (𝓝[>] 0) (𝓝 b))
    (inc : ∀ᶠ h in 𝓝[>] (0:ℝ), f (x+h) - f x ≤ h * budget h) : d ≤ b := by
  apply le_of_tendsto_of_tendsto der.tendsto_slope_zero_right lim
  filter_upwards [inc,self_mem_nhdsWithin] with h he hh
  rw [smul_eq_mul,inv_mul_le_iff₀ (show 0 < h from hh)]
  exact he

theorem entropy_rate {B : Beam} {ℏ x : ℝ} (rate : HasDerivAt B.s (B.ds x) x)
    (energy : ContinuousAt B.energy x)
    (increment : ∀ᶠ h in 𝓝[>] (0:ℝ),
      B.s (x+h) - B.s x ≤ h * (2 * Real.pi / ℏ * B.energy (x+h))) :
    B.ds x ≤ 2 * Real.pi / ℏ * B.energy x := by
  apply derivative_bound rate _ _ increment
  have h : Tendsto (fun t : ℝ => x + t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)))
  exact (energy.tendsto.comp h).const_mul _

section Gas
open MeasureTheory GasLightSheet GasFlux
variable {P ι : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {J V : ℝ → LightSheets.Screen} {R : ℝ → LightSheets.Tensor}
  {G ℏ c m : ℝ}

theorem gas_conditions (s : ι → Set ℝ) (a22 : A22 s) (i : ι) (included : levels p ⊆ s i)
    (shell : GasFlux.shell p m) (geom : Geometry (beam μ p F J V R) G c)
    (controls : Controls μ p F J V G ℏ c) :
    (beam μ p F J V R).Conditions G ℏ c := by
  obtain ⟨L,floor⟩ := a22 i
  exact GasLightSheet.conditions (L := L) (fun _ hx => floor (included hx)) shell geom controls

end Gas

section Capture
open AreaCapacity
variable {G ℏ A : ℝ} {R : Region}

/-- Recover the differential heat law from comparisons on finite mass
steps entirely inside the interval of a transfer. -/
theorem heat (hg : 0 < G) (hh : 0 < ℏ)
    (step : ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M,
      ∀ h, 0 < h → m+h < M →
        hawking G ℏ m * (p.entropy (m+h) - p.entropy m) ≤ h) :
    HeatLaw R G ℏ := by
  intro M p hp m hm
  have pos := hawking_pos hg hh hm.1
  rw [Transfer.cost,mul_comm,← le_div_iff₀ pos]
  apply derivative_bound (p.smooth m hm).hasDerivAt (fun _ => 1 / hawking G ℏ m)
    tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hm.2))] with h hh' lt
  rw [← mul_div_assoc,mul_one,le_div_iff₀ pos,mul_comm]
  exact step M p hp m hm h hh' (by have : h < M - m := lt; linarith)

theorem largest {N : ℕ} (top : IsGreatest {n | R.reads n} N) :
    Capturable R G A ↔ ∃ (M : ℝ) (p : Transfer M),
      R.available M p ∧ 0 ≤ M ∧ Scales.area G 1 M ≤ A ∧ Real.log N ≤ p.net := by
  have hn : 0 < N := top.2 R.one
  constructor
  · intro cap
    simpa only [record_entropy hn] using cap N top.1 hn
  · rintro ⟨M,p,hp,hm,ha,he⟩ W read hw
    refine ⟨M,p,hp,hm,ha,?_⟩
    rw [record_entropy hw]
    exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (top.2 read))).trans he

/-- No transfer is supplied by the fact that a record can be read. -/
def isolated : Region where
  reads _ := True
  one := trivial
  available _ _ := False

theorem missing_transfer (G ℏ A : ℝ) :
    HeatLaw isolated G ℏ ∧ ¬ Capturable isolated G A := by
  refine ⟨fun _ _ h => h.elim,fun cap => ?_⟩
  obtain ⟨_,_,h,_⟩ := cap 1 isolated.one Nat.one_pos
  exact h

end Capture
end
end FromAxioms.FluxCalibration
