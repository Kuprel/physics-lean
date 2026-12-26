import math.HorizonReadings
import math.ModeCutoff

/-!
# A finite thermometer for the Euclidean horizon period

A single nonzero frequency suffices. In a truncated Gibbs model the
partition function cancels from adjacent probabilities. The same
ratio governs the largest error of a bounded readout. Matching either
of these statistics to the accelerated detector is equivalent to
regularity of the Euclidean cone, with acceleration set to surface gravity.
-/
namespace Theory.HorizonCutoff
open Filter Topology Set Real Thermal Unruh ModeCutoff
open HorizonReadings (up down rates least_period)
noncomputable section

variable {h k ω c rs P g : ℝ}

def Regular (c rs P : ℝ) : Prop :=
  Tendsto (fun r => c * P * √(lapse rs r) / properDistance rs r)
    (𝓝[>] rs) (𝓝 (2 * π))

theorem regular_iff (hc : 0 < c) (hr : 0 < rs) :
    Regular c rs P ↔ P = 2 * π * c / surfaceGravity c rs :=
  ⟨fun smooth => (no_cone_iff c rs P hc hr).mp
    (tendsto_nhds_unique (cone_ratio_tendsto c rs P hc hr) smooth),
    fun e => e.symm ▸ no_cone_at_period c rs hc hr⟩

theorem gravity_pos (hc : 0 < c) (hr : 0 < rs) : 0 < surfaceGravity c rs := by
  rw [surfaceGravity_eq c rs hr.ne']
  positivity

theorem scale (hh : 0 < h) (hk : 0 < k) (hp : 0 < P) (ω : ℝ) :
    h*ω / (k*kmsTemperature h k P) = P*ω := by
  unfold kmsTemperature
  field_simp

/-- A measurement of levels 0 and 1 suffices at every finite cutoff
that contains both of them. -/
theorem adjacent (hh : 0 < h) (hk : 0 < k) (hp : 0 < P) (ω : ℝ) (N : ℕ) :
    let q := levels (h*ω) k (kmsTemperature h k P) (N+1)
    q 1 / q 0 = exp (-(P*ω)) := by
  intro q
  rw [← scale hh hk hp ω,← neg_div]
  have pos : 0 < q 0 := gibbs_pos _ _ _ _
  apply (div_eq_iff pos.ne').mpr
  simp [q,levels,gibbs,div_eq_mul_inv]

local notation "a₀" => surfaceGravity c rs
local notation "q₀" => up g c a₀ ω / down g c a₀ ω

theorem ratio_iff (hc : 0 < c) (hr : 0 < rs) (hw : 0 < ω) (hg : g ≠ 0) (N : ℕ) :
    Regular c rs P ↔ exp (-(P*ω)) ^ (N+1) = q₀ ^ (N+1) := by
  have ha := gravity_pos hc hr
  rw [regular_iff hc hr,(rates hc ha hw hg).2.2 _ (least_period hc ha),
    ← exp_natCast_mul,← exp_natCast_mul,exp_injective.eq_iff,
    mul_right_inj' (by positivity : ((N+1:ℕ):ℝ) ≠ 0),neg_inj,mul_left_inj' hw.ne']

theorem thermometer_iff (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hr : 0 < rs)
    (hp : 0 < P) (hw : 0 < ω) (hg : g ≠ 0) (N : ℕ) :
    let q := levels (h*ω) k (kmsTemperature h k P) (N+1)
    Regular c rs P ↔ q 1 / q 0 = q₀ := by
  rw [ratio_iff hc hr hw hg 0]
  dsimp only
  rw [adjacent hh hk hp, pow_one, pow_one]

/-- Even the largest bias over all bounded readouts, at *one* cutoff,
determines the geometric period. -/
theorem sharp_iff (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hr : 0 < rs)
    (hp : 0 < P) (hw : 0 < ω) (hg : g ≠ 0) (N : ℕ) :
    let q := levels (h*ω) k (kmsTemperature h k P) N
    Regular c rs P ↔ IsGreatest {r : ℝ | ∃ f : ℕ → ℝ, (∀ i, f i ∈ Icc 0 1) ∧
      r = |(∑ j : Fin (N+1), q j * f j) - ∑' n, modeWeight (P*ω) n * f n|} (q₀ ^ (N+1)) := by
  have e := scale hh hk hp ω
  have s := sharp (show 0 < h*ω / (k*kmsTemperature h k P) by rw [e]; positivity) N
  rw [e,tail] at s
  rw [ratio_iff hc hr hw hg N]
  exact ⟨fun eq => eq ▸ s,fun best => s.unique best⟩

/-- Continuum wave packets with narrowing frequency bands recover the
same sharp error, without assigning a single frequency to a packet. -/
theorem continuum (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hr : 0 < rs)
    (hp : 0 < P) (hw : 0 < ω) (smooth : Regular c rs P) (N : ℕ) :
    ∃ W : ℕ → ThermalPacket.Packet (VacuumModes.period (a₀/c)),
      (∀ n, HorizonReadings.band (W n) ω (1 / ((n:ℝ)+1))) ∧
      ∃ b, Tendsto (fun n => HorizonReadings.packetRatio
        (div_pos (gravity_pos hc hr) hc) (W n) ^ (N+1)) atTop (𝓝 b) ∧
        IsGreatest {r : ℝ | ∃ f : ℕ → ℝ, (∀ i, f i ∈ Icc 0 1) ∧
          r = |(∑ j : Fin (N+1), levels (h*ω) k (kmsTemperature h k P) N j * f j) -
            ∑' n, modeWeight (P*ω) n * f n|} b := by
  obtain ⟨W,band,lim⟩ := HorizonReadings.continuum hc (gravity_pos hc hr) hw one_ne_zero
  exact ⟨W,band,_,lim.pow _,(sharp_iff hh hk hc hr hp hw one_ne_zero N).mp smooth⟩

/-- For a Schwarzschild radius the geometric, thermal and finite detector
tests are equivalent. The single frequency and both truncation sizes are
arbitrary. In particular one fixed thermometer with two levels suffices. -/
theorem schwarzschild {G M : ℝ} (hG : 0 < G) (hm : 0 < M)
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hp : 0 < P) (hw : 0 < ω) (hg : g ≠ 0)
    (N L : ℕ) :
    let R := 2*G*M/c^2
    let a := surfaceGravity c R
    let ratio := up g c a ω / down g c a ω
    let q := levels (h*ω) k (kmsTemperature h k P)
    List.TFAE [
      Regular c R P,
      P = 2 * π * c / a,
      kmsTemperature h k P = Scales.temperature G h c k M,
      q (N+1) 1 / q (N+1) 0 = ratio,
      IsGreatest {r : ℝ | ∃ f : ℕ → ℝ, (∀ i, f i ∈ Icc 0 1) ∧
        r = |(∑ j : Fin (L+1), q L j * f j) - ∑' n, modeWeight (P*ω) n * f n|}
        (ratio ^ (L+1))] := by
  intro R a ratio q
  have hr : 0 < R := by unfold R; positivity
  tfae_have 1 ↔ 2 := regular_iff hc hr
  tfae_have 2 ↔ 3 := by
    rw [← hawking_temperature G h c k M hG hc hk hm]
    unfold kmsTemperature
    simp only [div_eq_mul_inv,mul_right_inj' hh.ne',inv_inj,mul_right_inj' hk.ne']
    rfl
  tfae_have 1 ↔ 4 := thermometer_iff hh hk hc hr hp hw hg N
  tfae_have 1 ↔ 5 := sharp_iff hh hk hc hr hp hw hg L
  tfae_finish

end
end Theory.HorizonCutoff
