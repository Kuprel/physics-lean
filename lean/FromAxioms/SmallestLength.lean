import Mathlib
import FromAxioms.CanonicalPair
import FromAxioms.Schwarzschild

/-!
# A smallest meaningful length, with both halves joined

The box "A smallest meaningful length" combines a quantum half and a gravity half.
`Connections.uncertain_probe_horizon` proved the two halves side by side: the momentum floor
`|ħ| / (2 Δx)` from the uncertainty relation, and, separately, the horizon condition for a
probe whose energy is put in by hand. Here the two are joined in one chain of inequalities.

1. **The uncertainty relation** (proved). For a canonical pair `A B - B A = i ħ` and a state
   of length one, `spread A ψ * spread B ψ ≥ |ħ| / 2` (`Uncertainty.canonical_pair`).
2. **The probe resolves `Δx`** (`Resolves`, a hypothesis). The position spread of the probe
   is at most `Δx`.
3. **The probe energy estimate** (`EnergyEstimate`, a named hypothesis, not a fact). The
   energy `E` that gravitates is at least `c` times the momentum spread. For a massless probe
   the root mean square of `c |p|` meets it (`rms_energy_estimate`), but that this is the
   energy that sets the horizon is part of the estimate.
4. **The horizon criterion** (`HorizonInside`, a named hypothesis, not a fact). The horizon
   radius `2 G E / c⁴` of that energy lies within `Δx`. For `G > 0`, `c > 0` and `E > 0`
   this radius is the one where Schwarzschild's lapse vanishes (`horizonInside_iff_lapse`).
   That a horizon inside `Δx` is what lets the probe see `Δx` is part of the estimate.

From these and `c > 0`, `planck_length_le` concludes `Δx ≥ √(G |ħ| / c³)`, the Planck
length. No sign is assumed for `G`: for `G ≤ 0` the root is `0` and the bound is only
`Δx ≥ 0`. The sign of `c` is needed: with `G < 0` and `c < 0` the hypotheses no longer bound
the momentum spread.

## Main results

* `planck_length_le`: the chain above, for any canonical pair.
* `planck_length_le_on_waves`: the same for position and momentum on wave functions
  (`CanonicalPair`), so the uncertainty half is about a pair that is built.
* `wave_probe_exists`: for every `G`, every `c > 0` and every `ħ`, a wave function, a length
  and an energy meet all the hypotheses of `planck_length_le_on_waves` at once.

## The factor `√2`

The box's equation `Δx ≥ √(2 G ħ / c³)` takes the probe energy to be about `ħ c / Δx`. The
uncertainty floor gives only `ħ c / (2 Δx)`, half of that, and so the length here is smaller
by `√2`. Both are estimates of the same size. `Edge.smallest_length` checks the arithmetic of
the box's version.
-/

namespace FromAxioms.SmallestLength

open FromAxioms.Uncertainty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The probe resolves `dx`.** Its position spread in the state `ψ` is at most `dx`. -/
def Resolves (A : H →ₗ[ℂ] H) (ψ : H) (dx : ℝ) : Prop := spread A ψ ≤ dx

/-- **The probe energy estimate.** This is an estimate taken as a hypothesis. The energy `E`
of the probe, the energy that gravitates, is at least `c` times its momentum spread. -/
def EnergyEstimate (c : ℝ) (B : H →ₗ[ℂ] H) (ψ : H) (E : ℝ) : Prop := c * spread B ψ ≤ E

/-- **The horizon criterion.** This is an estimate taken as a hypothesis. The horizon radius
`2 G E / c⁴` of the energy `E` lies within the distance `dx`, so the probe does not hide the
region it is meant to see. -/
def HorizonInside (G c E dx : ℝ) : Prop := 2 * G * E / c ^ 4 ≤ dx

/-- **The horizon radius is Schwarzschild's.** For positive energy, the radius in
`HorizonInside` is the radius where Schwarzschild's lapse vanishes, for the mass `E / c²`
with `G` and `c` put back (`m = G M / c²`). So the criterion says that every radius where the
lapse vanishes lies within `dx`. -/
theorem horizonInside_iff_lapse (G c E dx : ℝ) (hG : 0 < G) (hc : 0 < c) (hE : 0 < E) :
    HorizonInside G c E dx ↔
      ∀ r : ℝ, Schwarzschild.lapse (G / c ^ 2 * (E / c ^ 2)) r⁻¹ = 0 → r ≤ dx := by
  have hrs : 2 * (G / c ^ 2) * (E / c ^ 2) = 2 * G * E / c ^ 4 := by
    field_simp
  have hpos : 0 < 2 * (G / c ^ 2) * (E / c ^ 2) := by positivity
  unfold HorizonInside
  rw [← hrs]
  constructor
  · intro h r hf
    have hr : r ≠ 0 := by
      rintro rfl
      simp [Schwarzschild.lapse] at hf
    rw [(Schwarzschild.lapse_eq_zero_iff _ _ r hr).1 hf]
    exact h
  · intro h
    exact h _ ((Schwarzschild.lapse_eq_zero_iff _ _ _ hpos.ne').2 rfl)

/-- **A massless probe meets the energy estimate.** If the probe's energy is `c |p|`, its root
mean square in the state `ψ` is `c ‖B ψ‖`, where `B` is momentum. That is at least `c` times
the momentum spread, because the spread squared is `‖B ψ‖²` minus the squared average. -/
theorem rms_energy_estimate (B : H →ₗ[ℂ] H) (hB : B.IsSymmetric) (ψ : H) (hψ : ‖ψ‖ = 1)
    (c : ℝ) (hc : 0 ≤ c) :
    EnergyEstimate c B ψ (c * ‖B ψ‖) := by
  unfold EnergyEstimate
  apply mul_le_mul_of_nonneg_left _ hc
  have hsq := spread_sq B hB ψ hψ
  have hnorm : ‖B ψ‖ ^ 2 = (inner ℂ ψ (B (B ψ))).re := by
    rw [norm_sq_eq, hB ψ (B ψ)]
  have hs : 0 ≤ spread B ψ := norm_nonneg _
  have hn : 0 ≤ ‖B ψ‖ := norm_nonneg _
  nlinarith [sq_nonneg (mean B ψ)]

/-- **Uncertainty plus a horizon gives the Planck length.** Let `A` and `B` be a canonical
pair, `A B - B A = i ħ`, and `ψ` a state of length one. Suppose the probe resolves `dx`, its
energy `E` meets the probe energy estimate, and the horizon of `E` lies within `dx`. Then
`dx ≥ √(G |ħ| / c³)`.

The chain: `|ħ| / 2 ≤ spread A ψ · spread B ψ` by the uncertainty relation, then
`spread A ψ ≤ dx` and `c · spread B ψ ≤ E ≤ dx c⁴ / (2 G)`. Together
`G |ħ| ≤ dx² c³`. Both estimates enter as hypotheses.

No sign is assumed for `G`; for `G ≤ 0` the root is `0`. The hypothesis `c > 0` is needed:
for `G < 0` and `c < 0` the horizon criterion only bounds `E` from below, and the conclusion
can fail. -/
theorem planck_length_le (A B : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hbar : ℝ) (hcomm : ∀ ψ : H, A (B ψ) - B (A ψ) = (Complex.I * (hbar : ℂ)) • ψ)
    (ψ : H) (hψ : ‖ψ‖ = 1) (G c dx E : ℝ) (hc : 0 < c)
    (hres : Resolves A ψ dx) (hen : EnergyEstimate c B ψ E)
    (hhor : HorizonInside G c E dx) :
    Real.sqrt (G * |hbar| / c ^ 3) ≤ dx := by
  unfold Resolves at hres
  unfold EnergyEstimate at hen
  unfold HorizonInside at hhor
  have hsA : 0 ≤ spread A ψ := norm_nonneg _
  have hsB : 0 ≤ spread B ψ := norm_nonneg _
  have hx : 0 ≤ dx := hsA.trans hres
  have hc3 : 0 < c ^ 3 := by positivity
  rcases le_or_gt G 0 with hG | hG
  · -- For `G ≤ 0` the radicand is at most `0`, so the root is `0`.
    have hrad : G * |hbar| / c ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hG (abs_nonneg _))
        hc3.le
    rw [Real.sqrt_eq_zero'.mpr hrad]
    exact hx
  have heis := canonical_pair A B hA hB hbar hcomm ψ hψ
  have hc4 : (0 : ℝ) < c ^ 4 := by positivity
  rw [div_le_iff₀ hc4] at hhor
  -- `2 G c sB ≤ 2 G E ≤ dx c⁴`, so `2 G sB ≤ dx c³`.
  have h1 : 2 * G * (c * spread B ψ) ≤ dx * c ^ 4 :=
    (mul_le_mul_of_nonneg_left hen (by positivity)).trans hhor
  have h2 : 2 * G * spread B ψ ≤ dx * c ^ 3 := by
    have h3 : c * (2 * G * spread B ψ) ≤ c * (dx * c ^ 3) := by
      have h4 : c * (dx * c ^ 3) = dx * c ^ 4 := by ring
      rw [h4]
      linarith
    exact le_of_mul_le_mul_left h3 hc
  -- `G |ħ| ≤ 2 G sA sB ≤ sA dx c³ ≤ dx² c³`.
  have h5 : G * |hbar| ≤ 2 * G * (spread A ψ * spread B ψ) := by nlinarith
  have h6 : 2 * G * (spread A ψ * spread B ψ) ≤ spread A ψ * (dx * c ^ 3) := by
    have h7 := mul_le_mul_of_nonneg_left h2 hsA
    linarith
  have h8 : spread A ψ * (dx * c ^ 3) ≤ dx * (dx * c ^ 3) :=
    mul_le_mul_of_nonneg_right hres (by positivity)
  rw [Real.sqrt_le_left hx, div_le_iff₀ hc3]
  nlinarith

/-- **The same on wave functions.** Position and momentum on wave functions on the line
(`CanonicalPair`) are a canonical pair. So for a wave function with `∫ |ψ x|² dx = 1` that
resolves `dx`, with the probe energy estimate and the horizon criterion, `dx` is at least the
Planck length `√(G |ħ| / c³)`. As in `planck_length_le`, `c > 0` is assumed and no sign of
`G` is. -/
theorem planck_length_le_on_waves (hbar : ℝ) (ψ : CanonicalPair.Wave)
    (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1) (G c dx E : ℝ) (hc : 0 < c)
    (hres : Resolves CanonicalPair.position ψ dx)
    (hen : EnergyEstimate c (CanonicalPair.momentum hbar) ψ E)
    (hhor : HorizonInside G c E dx) :
    Real.sqrt (G * |hbar| / c ^ 3) ≤ dx :=
  planck_length_le CanonicalPair.position (CanonicalPair.momentum hbar)
    CanonicalPair.position_symmetric (CanonicalPair.momentum_symmetric hbar) hbar
    (CanonicalPair.commutator hbar) ψ ((CanonicalPair.Wave.norm_eq_one_iff ψ).mpr hψ)
    G c dx E hc hres hen hhor

/-- **The hypotheses can hold together.** For every `G`, every `c > 0` and every `ħ` there is
a wave function of length one, a length `dx` and an energy `E` with the probe resolving `dx`, the
probe energy estimate met, and the horizon of `E` within `dx`. The energy is the root mean
square energy `c ‖p ψ‖` of a massless probe. -/
theorem wave_probe_exists (G c hbar : ℝ) (hc : 0 < c) :
    ∃ (ψ : CanonicalPair.Wave) (dx E : ℝ), (∫ x, ‖ψ x‖ ^ 2 = 1) ∧
      Resolves CanonicalPair.position ψ dx ∧
      EnergyEstimate c (CanonicalPair.momentum hbar) ψ E ∧ HorizonInside G c E dx := by
  obtain ⟨ψ, hψ⟩ := CanonicalPair.exists_unit
  set E := c * ‖CanonicalPair.momentum hbar ψ‖ with hEdef
  have hr := le_abs_self (2 * G * E / c ^ 4)
  have hr0 := abs_nonneg (2 * G * E / c ^ 4)
  have hsA : 0 ≤ spread CanonicalPair.position ψ := norm_nonneg _
  refine ⟨ψ, spread CanonicalPair.position ψ + |2 * G * E / c ^ 4|, E, hψ, ?_, ?_, ?_⟩
  · unfold Resolves
    linarith
  · exact rms_energy_estimate _ (CanonicalPair.momentum_symmetric hbar) ψ
      ((CanonicalPair.Wave.norm_eq_one_iff ψ).mpr hψ) c hc.le
  · unfold HorizonInside
    linarith

end FromAxioms.SmallestLength
