import FromAxioms.WeakResponse
import FromAxioms.WeakSpectrum

/-!
# Detecting a genuine two-derivative term with one static shear

Measure the 12 component of the response to a unit 12 stress at
spatial momentum along axis 3. Reflections decouple this measurement
from every other component, without gauge fixing. A positive spectral
representation of this single measurement suffices to rule out a
vanishing quadratic term. Neither the tensor propagator nor a nonzero
zero-mass residue is assumed.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse
open Filter Topology MeasureTheory

def spatial : Vec := ![0,0,0,1]

theorem stress_conserved (t : ℝ) : Reciprocity.Conserved (t • spatial) tH12 := by
  intro j
  fin_cases j <;> simp [contract, spatial, tH12, Fin.sum_univ_four, vec4_2, vec4_3]

def project (i : Fin 4) (h : Field) := h - push (diagonal (flip i)) h

theorem project_entry (i : Fin 4) (h : Field) (r s : Fin 4) :
    project i h r s = h r s - flip i r * (flip i s * h r s) := by
  simp [project, push_mul, mulVec_diagonal]

theorem project_shear {h : Field} (hh : Sym h) :
    project 1 (project 2 h) = (4 * h 1 2) • tH12 := by
  apply funext
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply funext <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [project_entry, flip, tH12, vec4_2, vec4_3, hh 2 1] <;> ring

variable {K : Symbol} {μ : Measure ℝ}

theorem Covariant.project_eq (H : Covariant K) (t : ℝ) (h : Field)
    (i : Fin 4) (hi : i ≠ 3) :
    K (t • spatial) (project i h) = project i (K (t • spatial) h) := by
  have hv : diagonal (flip i) *ᵥ spatial = spatial := by
    funext l
    fin_cases l <;> simp [mulVec_diagonal, spatial, flip, Ne.symm hi, vec4_2, vec4_3]
  have he := H _ (flip_frame i) (t • spatial) h
  rw [mulVec_smul, hv] at he
  rw [project, map_sub, he, project]

def stiffness (K : Symbol) (t : ℝ) := K (t • spatial) tH12 1 2

theorem Covariant.isolate (H : Covariant K) (t : ℝ) {h : Field} (hh : Sym h) :
    K (t • spatial) h 1 2 = stiffness K t * h 1 2 := by
  have he := congrArg (fun v : Field => K (t • spatial) v 1 2) (project_shear hh)
  rw [H.project_eq _ _ 1 (by decide), H.project_eq _ _ 2 (by decide), map_smul] at he
  simp only [project_entry, flip, Pi.smul_apply, smul_eq_mul] at he
  simp [show (1:Fin 4) ≠ 2 by decide, show (2:Fin 4) ≠ 1 by decide] at he
  unfold stiffness
  linarith

theorem shear_test (K : Symbol) :
    leading K spatial tH12 1 2 = shearCoeff K := by
  rw [leading_eq]
  simp [candidate, spatial, ksq_eq, tH12, eta_12, vec4_2, vec4_3]

theorem Regular.stiffness_limit (H : Regular K) :
    Tendsto (fun t => (t^2)⁻¹ * stiffness K t) (𝓝[>] 0) (𝓝 (shearCoeff K)) := by
  have hc : Continuous (fun A : Op => A tH12 1 2) := by fun_prop
  have ht := (hc.tendsto _).comp (H.limit spatial)
  simpa only [Function.comp_def, quotient, _root_.smul_apply, _root_.sub_apply,
    H.constant tH12_symm, sub_zero, Pi.smul_apply, smul_eq_mul,
    H.leading_term spatial tH12_symm, shear_test, stiffness] using ht


/-- One static experiment, for all sufficiently small positive momenta.
The measured shear is a superposition of responses of free massive modes
with a common nonnegative measure. The remaining components are free. -/
structure SpectralTest (K : Symbol) (μ : Measure ℝ) : Prop where
  finite : Integrable weight μ
  response : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (h : Field) (y : ℝ → ℝ),
    Sym h ∧ K (t • spatial) h = tH12 ∧
    (∀ᵐ m ∂μ, (t^2 + m^2) * y m = 1) ∧ h 1 2 = ∫ m, y m ∂μ

theorem SpectralTest.inverse (hs : SpectralTest K μ) (hc : Covariant K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, stiffness K t * green μ t = 1 := by
  filter_upwards [hs.response, self_mem_nhdsWithin] with t ht hp
  obtain ⟨h,y,hh,hk,hy,hg⟩ := ht
  have he : y =ᵐ[μ] fun m => (t^2 + m^2)⁻¹ := by
    have ht' : 0 < t := hp
    filter_upwards [hy] with m hm
    apply mul_left_cancel₀ (by positivity : t^2 + m^2 ≠ 0)
    exact hm.trans (mul_inv_cancel₀ (by positivity : t^2 + m^2 ≠ 0)).symm
  rw [green, ← integral_congr_ae he, ← hg, ← hc.isolate t hh, hk]
  rfl

/-- In particular the spectral weight at mass zero cannot vanish.
It fixes the normalization of the shear coefficient. -/
theorem residue (H : Regular K) (hs : SpectralTest K μ) :
    shearCoeff K * μ.real {0} = 1 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (H.stiffness_limit.mul (green_limit hs.finite)) tendsto_const_nhds
  filter_upwards [hs.inverse H.frames, self_mem_nhdsWithin] with t he hp
  have ht : 0 < t := hp
  calc
    _ = ((t^2)⁻¹ * t^2) * (stiffness K t * green μ t) := by ring
    _ = 1 := by rw [he, inv_mul_cancel₀ (by positivity : t^2 ≠ 0), mul_one]

theorem positive (H : Regular K) (hs : SpectralTest K μ) :
    0 < shearCoeff K ∧ 0 < μ.real {0} := by
  have hm : 0 < shearCoeff K * μ.real {0} := (residue H hs).symm ▸ zero_lt_one
  have ha := pos_of_mul_pos_left hm measureReal_nonneg
  exact ⟨ha, pos_of_mul_pos_right hm ha.le⟩

/-- A nonzero two-derivative operator, with a uniform fourth-order
remainder. The trace coefficient is still independent here. -/
theorem two_derivative (H : Regular K) (hs : SpectralTest K μ) :
    ∃ (a c R : ℝ), 0 < a ∧ a * μ.real {0} = 1 ∧ 0 < R ∧
    ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - candidate a (-a) c (-c) a k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  obtain ⟨R,hR,hr⟩ := H.low_energy
  exact ⟨shearCoeff K, traceCoeff K, R, (positive H hs).1, residue H hs, hR, hr⟩

end
end FromAxioms.WeakField
