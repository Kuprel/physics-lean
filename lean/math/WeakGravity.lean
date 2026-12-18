import math.WeakResponse

/-!
# Weak-field uniqueness from the full response

Test the ratio of source to a nonzero component of tidal curvature as
the wavelength grows. This test uses the original equation and does not
refer to any polynomial approximation. A physical spectrum that covers
these free waves is precisely what the stability argument needs.
This route is independent of the static spectral representation.
-/
namespace Theory.WeakField
noncomputable section
open Matrix Forces VariationalResponse
open Filter Topology

/-- A curvature-carrying disturbance requiring asymptotically negligible
source per unit curvature. Only the momentum direction is held fixed. -/
def Free (K : Symbol) (k : Vec) (h : Field) : Prop :=
  Sym h ∧ ∃ i j l m, riemann k h i j l m ≠ 0 ∧
    Tendsto (fun t : ℝ => (riemann (t • k) h i j l m)⁻¹ • K (t • k) h) (𝓝[>] 0) (𝓝 0)

def CoversWaves (K : Symbol) (Ω : Set Vec) : Prop :=
  ∀ k h, Free K k h → k ∈ closure Ω ∨ -k ∈ closure Ω

variable {K : Symbol} {Ω : Set Vec} {E : ℝ}

theorem Regular.ratio (H : Regular K) (k : Vec) {h : Field} (hh : Sym h)
    (i j l m : Fin 4) :
    Tendsto (fun t : ℝ => (riemann (t • k) h i j l m)⁻¹ • K (t • k) h) (𝓝[>] 0)
      (𝓝 ((riemann k h i j l m)⁻¹ • leading K k h)) := by
  have hc : Continuous (fun A : Op => (riemann k h i j l m)⁻¹ • A h) := by fun_prop
  rw [← H.leading_term k hh]
  apply ((hc.tendsto _).comp (H.limit k)).congr'
  apply Eventually.of_forall
  intro t
  have ht : riemann (t • k) h i j l m = t^2 * riemann k h i j l m := by
    simp only [riemann, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Function.comp_apply, quotient, _root_.smul_apply, _root_.sub_apply,
    H.constant hh, sub_zero, ht, _root_.mul_inv_rev, smul_smul]

theorem Regular.free_iff (H : Regular K) (k : Vec) (h : Field) :
    let a := shearCoeff K
    let c := traceCoeff K
    Free K k h ↔ SpinTwoSpectrum.Mode a (-a) c (-c) a k h := by
  constructor
  · rintro ⟨hh,i,j,l,m,hn,ht⟩
    have he := tendsto_nhds_unique (H.ratio k hh i j l m) ht
    exact ⟨hh, (smul_eq_zero.mp he).resolve_left (inv_ne_zero hn), i,j,l,m,hn⟩
  · rintro ⟨hh,hz,i,j,l,m,hn⟩
    change leading K k h = 0 at hz
    refine ⟨hh,i,j,l,m,hn,?_⟩
    simpa only [hz, smul_zero] using H.ratio k hh i j l m

theorem Regular.coverage (H : Regular K) :
    let a := shearCoeff K
    let c := traceCoeff K
    CoversWaves K Ω ↔ SpinTwoSpectrum.Covers a (-a) c (-c) a Ω := by
  simp only [CoversWaves, SpinTwoSpectrum.Covers, H.free_iff]
end
end Theory.WeakField

namespace Theory.WeakField
noncomputable section
open Matrix Forces VariationalResponse
open Filter Topology

variable {K : Symbol} {Ω : Set Vec} {E : ℝ}

/-- Start from conservation, regularity, the physical interpretation of
free waves and a lower energy bound. The leading operator is nonzero,
comes from an action and has the Einstein ratio. -/
theorem Regular.gravity (H : Regular K) (hc : CoversWaves K Ω)
    (hs : SpinTwoSpectrum.Covariant Ω) (hf : PremiseLinks.EnergyFloor (SpinTwoSpectrum.energies Ω) E) :
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  have hm := H.coverage.mp hc
  have hw := conserves K
  have hn := SpinTwoSpectrum.nonzero hw hm hs hf
  have hr := SpinTwoSpectrum.reciprocal hw hm hs hf
  have hb := (SpinTwoSpectrum.stable_iff hw).mpr ⟨hn,hr⟩
  obtain ⟨R,hR,hb'⟩ := control H.smooth
  exact ⟨hn, generates_quadratic hr, R,hR, fun _ hk _ hh => H.einstein_error hb' hk hh hb⟩
end
end Theory.WeakField
