import math.PhysicalSpinTwo
import math.WeakGravity

/-!
# Long-wavelength coverage for the original field equation

A metric packet is asymptotically source free if its source divided by
the squared momentum scale tends to zero. Both this test and the matrix
coefficients defining the spectrum are specified before taking derivatives
of K. For a regular response the resulting spectrum agrees with the one
computed from its second derivative.
-/

namespace Theory.WeakFieldPackets
noncomputable section
open WeakField GravitonMomentum CurvatureTranslations Forces VariationalResponse
  MeasureTheory Filter Set Topology
open scoped InnerProductSpace

def Unforced (K : Symbol) (p : Vec) (h : Field) : Prop :=
  Tendsto (fun t : ℝ => (t^2)⁻¹ • K (t • p) h) (𝓝[>] 0) (𝓝 0)

def Packet (K : Symbol) (f : Space) : Prop :=
  ∃ (H : Vec → Field) (g : Space), Continuous H ∧ (∀ p, Sym (H p)) ∧
    (∀ p, Unforced K p (H p)) ∧
    ∀ᵐ p ∂volume, f p = (scalar p (H p) : ℂ) * g p ∧ (g p ≠ 0 → CurvaturePackets.allowed p)

def Reads (K : Symbol) (p : Vec) : Prop :=
  ∃ (f : Space) (ν : Measure Vec), Packet K f ∧ IsFiniteMeasure ν ∧
    (∀ L, charFunDual ν L = ⟪f,translation L f⟫_ℂ) ∧ p ∈ ν.support

def spectrum (K : Symbol) := closure (gravitons ∪ {p | Reads K p})

variable {K : Symbol} (hK : Regular K)

include hK

theorem unforced (p : Vec) {h : Field} (hh : Sym h) :
    Unforced K p h ↔ leading K p h = 0 := by
  have c : Continuous (fun A : Op => A h) := by fun_prop
  have he := (c.tendsto _).comp (hK.limit p)
  simp only [Function.comp_def,quotient,_root_.smul_apply,_root_.sub_apply,hK.constant hh,
    sub_zero,hK.leading_term p hh] at he
  exact ⟨fun t => tendsto_nhds_unique he t,fun e => by rw [e] at he; exact he⟩

theorem packet (f : Space) :
    let a := shearCoeff K
    let c := traceCoeff K
    Packet K f ↔ CurvaturePackets.Packet a (-a) c (-c) a f := by
  constructor
  · rintro ⟨H,g,hc,hs,h0,he⟩
    exact ⟨H,g,hc,hs,fun p => (unforced hK p (hs p)).mp (h0 p),he⟩
  rintro ⟨H,g,hc,hs,h0,he⟩
  exact ⟨H,g,hc,hs,fun p => (unforced hK p (hs p)).mpr (h0 p),he⟩

theorem spectrum_eq :
    let a := shearCoeff K
    let c := traceCoeff K
    spectrum K = PhysicalSpinTwo.joint a (-a) c (-c) a := by
  simp only [spectrum,PhysicalSpinTwo.joint,Reads,PhysicalSpinTwo.Reads,packet hK]

theorem covers : CoversWaves K (spectrum K) := by
  rw [spectrum_eq hK]
  exact hK.coverage.mpr (PhysicalSpinTwo.covers (conserves K))

theorem covariant : SpinTwoSpectrum.Covariant (spectrum K) := by
  rw [spectrum_eq hK]
  exact PhysicalSpinTwo.covariant (conserves K)
end
end Theory.WeakFieldPackets

namespace Theory.WeakFieldPackets
noncomputable section
open WeakField GravitonMomentum CurvatureTranslations Forces VariationalResponse
  MeasureTheory Filter Set Topology
open scoped InnerProductSpace

variable {K : Symbol} (hK : Regular K)

include hK

variable {E : ℝ} (hf : PremiseLinks.EnergyFloor (SpinTwoSpectrum.energies (spectrum K)) E)
include hf

theorem physical_spectrum : spectrum K = closure gravitons := by
  rw [spectrum_eq hK] at hf ⊢
  exact PhysicalSpinTwo.light_only (conserves K)
    ((PhysicalSpinTwo.criterion (conserves K)).mp ⟨E,hf⟩)

theorem helicities : CoversWaves K gravitons := by
  have h := covers hK
  rw [physical_spectrum hK hf] at h
  simpa only [CoversWaves,closure_closure] using h

theorem gravity :
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ :=
  hK.gravity (covers hK) (covariant hK) hf
end
end Theory.WeakFieldPackets
