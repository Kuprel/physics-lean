import math.BornScattering
import math.OscillatorPackets
import physics.CanonicalUnits

/-!
# Scattering and the harmonic oscillator in SI units

Specialize the common positive scale in both problems to the reduced
Planck constant. The mathematical results take the operators and
potential as data.
-/
namespace Theory.CanonicalUnits
open Scales SchrodingerMath Scattering MeasureTheory Filter Complex Line Oscillator
open scoped Real InnerProductSpace ContDiff Topology
noncomputable section

variable {m w : ℝ} (hm : 0 < m) (hw : 0 < w)
variable {V : Three → ℝ} (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)

include hm hv hk in
theorem wave_operators (l : ℝ) :
    let c := hbar_SI^2/(2*m)
    let G := perturbed c (scaled hv.continuous hk l)
    ∃ Wp Wm : Fourier.Space Three →ₗᵢ[ℂ] Fourier.Space Three,
      Cook.WaveOperator (Packets.free c) G atTop Wp ∧
      Cook.WaveOperator (Packets.free c) G atBot Wm :=
  three_dimensional hv hk reduced_planck_pos hm l

include hm hv hk in
/-- The same limits with physical time as the parameter. -/
theorem wave_limits (l : ℝ) :
    let c := hbar_SI^2/(2*m)
    let F := Packets.free (X := Three) c
    let G := perturbed c (scaled hv.continuous hk l)
    ∃ Wp Wm : Fourier.Space Three →ₗᵢ[ℂ] Fourier.Space Three, ∀ x,
      Tendsto (fun t => G.U (-(t/hbar_SI)) (F.U (t/hbar_SI) x)) atTop (𝓝 (Wp x)) ∧
      Tendsto (fun t => G.U (-(t/hbar_SI)) (F.U (t/hbar_SI) x)) atBot (𝓝 (Wm x)) := by
  obtain ⟨Wp,Wm,hp,hn⟩ := wave_operators hm hv hk l
  exact ⟨Wp,Wm,fun x => ⟨(hp x).comp (tendsto_id.atTop_div_const reduced_planck_pos),
    (hn x).comp (tendsto_id.atBot_div_const reduced_planck_pos)⟩⟩

include hm hv hk in
theorem scattering_amplitude :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ l : ℝ, |l| < δ → ∀ k : Three, 0 < ‖k‖ →
      let a : ℂ := ↑(l*m/(2*π*hbar_SI^2) : ℝ)
      ∃ ψ : Three → ℂ, Born.Outgoing V a k ψ ∧ (∀ ψ', Born.Outgoing V a k ψ' → ψ' = ψ) ∧
        Born.Stationary (hbar_SI^2/(2*m)) l V k ψ ∧
        ∀ k' : Three, ‖k'‖ = ‖k‖ → ∃ f : ℂ,
          Born.Amplitude k (‖k‖⁻¹ • k') ψ f ∧
          ‖f - -a * (∫ x, exp (↑⟪k-k',x⟫_ℝ * I) * ↑(V x))‖ ≤ C * l^2 :=
  Born.scattering hv hk reduced_planck_pos hm

theorem oscillator_levels (n : ℕ) :
    let b := basis (width_pos reduced_planck_pos hm hw)
    (b n, (↑(hbar_SI*w*(n+1/2) : ℝ):ℂ) • b n) ∈
      (hamiltonian reduced_planck_pos hm hw).graph :=
  eigenbasis reduced_planck_pos hm hw n

theorem oscillator_equation {f g : Line.H}
    (hg : (f,g) ∈ (hamiltonian reduced_planck_pos hm hw).graph) (t : ℝ) :
    let U := (evolution (width_pos reduced_planck_pos hm hw) w).U
    (U t f,U t g) ∈ (hamiltonian reduced_planck_pos hm hw).graph ∧
    HasDerivAt (fun u => U u f) ((-I/(hbar_SI:ℂ)) • U t g) t :=
  Oscillator.schrodinger reduced_planck_pos hm hw hg t

theorem oscillator_motion {f : Line.H} (hn : ‖f‖ = 1) (hg : Gaussian f) :
    ∃ q p, FiniteMoments hbar_SI f q p ∧ ∀ t : ℝ,
      let U := (evolution (width_pos reduced_planck_pos hm hw) w).U t
      ∃ qt pt, FiniteMoments hbar_SI (U f) qt pt ∧ Gaussian (U f) ∧
        mean (U f) qt = Real.cos (w*t)*mean f q + (Real.sin (w*t)/(m*w))*mean f p ∧
        mean (U f) pt = Real.cos (w*t)*mean f p - m*w*Real.sin (w*t)*mean f q ∧
        variance (U f) qt = variance f (orbitQ m w t q p) :=
  packet_motion reduced_planck_pos hm hw hn hg

end
end Theory.CanonicalUnits
