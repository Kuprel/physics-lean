import math.AxialMeasure
import math.LorentzDual

/-!
# Anomaly matching in the neutral pion channel

The polarization tensor is the determinant with rows k, ε, l, η.
This fixes the pion phase and orientation. The pion pole is isolated
after stripping this tensor, so the soft limit never divides by a
vanishing physical determinant.
-/
namespace Theory.Axial
open QEDScattering (Four)
open PauliLubanski (vol)
open Filter Matrix
open scoped Real Topology
noncomputable section

def wave (k ε : Four) : Form := fun i j => k i * ε j - k j * ε i

theorem one_wave (k ε : Four) : pf (wave k ε) = 0 := by
  unfold pf wave
  ring

theorem two_waves (k ε l η : Four) : pf (wave k ε + wave l η) = vol k ε l η := by
  rw [← PauliLubanski.volume_identity,PauliLubanski.pair_eq]
  simp [pf,wave,PauliLubanski.dual,PauliLubanski.lie,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem gauge_wave (k ε : Four) (t : ℝ) : wave k (ε + t • k) = wave k ε := by
  funext i j
  simp only [wave,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem ward_tensor (k ε l η : Four) (s t : ℝ) :
    vol k (ε + s • k) l (η + t • l) = vol k ε l η := by
  rw [← two_waves,gauge_wave,gauge_wave,two_waves]

theorem bose (k ε l η : Four) : vol k ε l η = vol l η k ε := by
  rw [← two_waves,add_comm,two_waves]

theorem two_photon_dirac (q : ℝ) (k ε l η : Four) :
    density q (wave k ε + wave l η) - density q (wave k ε) - density q (wave l η) =
      q^2/(2*π^2) * vol k ε l η := by
  unfold density
  rw [two_waves,one_wave,one_wave]
  ring

/-- Three colours with isovector generator diag(1/2,−1/2).
Any flavour-independent singlet contribution cancels. -/
def isovector (e common : ℝ) (F : Form) :=
  ((3 * density (2*e/3) F + common) - (3 * density (-e/3) F + common))/2

theorem colour_charge (e common : ℝ) (F : Form) :
    isovector e common F = e^2 / (4*π^2) * pf F := by
  unfold isovector density
  ring

theorem isovector_tensor (e common : ℝ) (k ε l η : Four) :
    isovector e common (wave k ε + wave l η) = e^2/(4*π^2) * vol k ε l η := by
  rw [colour_charge,two_waves]

theorem dirac_to_pion {F : Four → Form} {e : ℝ} {u : Heat (2*e/3) F}
    {d : Heat (-e/3) F} (U : Compression u) (D : Compression d)
    {up down Pu Pd : ℝ} (hu : Ward U up 0 Pu) (hd : Ward D down 0 Pd) :
    3*(up-down)/2 = e^2/(4*π^2) * pf (F 0) := by
  rw [abj U hu,abj D hd]
  ring

/-- The only massless pole in this longitudinal form factor is the pion.
The two photon legs are on shell. The Ward equation is imposed for
positive virtuality approaching zero. -/
structure Pole (divergence f : ℝ) where
  formFactor : ℝ → ℝ
  regular : ℝ → ℝ
  finite : ContinuousAt regular 0
  onShell : ContinuousAt formFactor 0
  identity : ∀ᶠ s in 𝓝[>] (0:ℝ),
    s * (f * formFactor s / s + regular s) = divergence

variable {e f divergence : ℝ}

theorem pole_residue (P : Pole divergence f) : f * P.formFactor 0 = divergence := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((P.onShell.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul f).add
    (hs.mul (P.finite.tendsto.mono_left nhdsWithin_le_nhds))
  rw [zero_mul,add_zero] at hl
  apply tendsto_nhds_unique hl
  apply (tendsto_const_nhds (x := divergence)).congr'
  filter_upwards [P.identity,self_mem_nhdsWithin] with s h hs'
  rw [mul_add,mul_div_cancel₀ _ (show 0 < s from hs').ne'] at h
  exact h.symm

/-- Two linearly independent test waves with determinant one fix the
normalization of the invariant form factor. -/
def standardPair := wave (QEDLoop.unit 0) (QEDLoop.unit 1) +
  wave (QEDLoop.unit 2) (QEDLoop.unit 3)

theorem unit_pf : pf standardPair = 1 := by
  simp +decide [standardPair,pf,wave,QEDLoop.unit]

theorem neutral_pion {F : Four → Form} (hF : F 0 = standardPair)
    {u : Heat (2*e/3) F} {d : Heat (-e/3) F} (U : Compression u) (D : Compression d)
    {up down Pu Pd : ℝ} (hu : Ward U up 0 Pu) (hd : Ward D down 0 Pd)
    (P : Pole (3*(up-down)/2) f) (hf : f ≠ 0) :
    P.formFactor 0 = e^2/(4*π^2*f) := by
  have he := (pole_residue P).trans (dirac_to_pion U D hu hd)
  rw [hF,unit_pf,mul_one] at he
  rw [div_mul_eq_div_div, ← he,mul_div_cancel_left₀ _ hf]

theorem pion_amplitude (P : Pole divergence f) (hf : f ≠ 0) (k ε l η : Four)
    (h : divergence = isovector e 0 standardPair) :
    P.formFactor 0 * vol k ε l η = e^2/(4*π^2*f) * vol k ε l η := by
  have he := (pole_residue P).trans h
  rw [colour_charge,unit_pf,mul_one] at he
  rw [div_mul_eq_div_div, ← he,mul_div_cancel_left₀ _ hf]

end
end Theory.Axial
