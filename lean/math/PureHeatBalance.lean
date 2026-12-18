import math.PureSpectral
import math.CorrelatedBath

/-!
# Exact heat balance and all equality cases

The bath basis is the energy eigenbasis, with repetitions allowed in the
spectrum. The incoming joint density matrix may contain arbitrary correlations.
The inverse temperature β need not be positive. All entropies are in nats.
-/
noncomputable section
namespace Theory.HeatBalance
open Matrix Composite Shannon Thermal CorrelatedBath RelativeEntropy PureSpectral Real
open scoped Kronecker ComplexOrder

variable {A B : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B]

/-- Normalized exponential weights, including the infinite-temperature case. -/
def bath (E : B → ℝ) (β : ℝ) : Matrix B B ℂ := density (fun i => β * E i) 1 1

def energy (E : B → ℝ) (ρ : Matrix B B ℂ) := meanEnergy E (fun i => (ρ i i).re)

theorem thermal (E : B → ℝ) (β : ℝ) :
    (bath E β).PosSemidef ∧ (bath E β).trace = 1 :=
  density_state _ 1 1

theorem full_support (E : B → ℝ) (β : ℝ) {ρ : Matrix B B ℂ} (hp : ρ.PosSemidef) :
    Supported ρ (bath E β) := by
  apply (supported_iff_kernel hp (thermal E β).1).mpr
  intro v h
  have hv : v = 0 := by
    funext i
    have hz := congrFun h i
    simp only [bath,density,mulVec_diagonal,Pi.zero_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (Complex.ofReal_ne_zero.mpr (gibbs_pos _ _ _ i).ne')
  rw [hv,mulVec_zero]

theorem cross_entropy (E : B → ℝ) (β : ℝ) {ρ : Matrix B B ℂ} (ht : ρ.trace = 1) :
    (ρ * cfc log (bath E β)).trace.re =
      -β * energy E ρ - log (partition (fun i => β * E i) 1 1) := by
  let e := fun i => β * E i
  have hlog (i : B) : log (gibbs e 1 1 i) = -β * E i - log (partition e 1 1) := by
    rw [gibbs,log_div (exp_pos _).ne' (partition_pos _ _ _).ne',log_exp]
    simp [e]
  have htr : ∑ i, (ρ i i).re = 1 := by
    rw [← Complex.re_sum,show ∑ i, ρ i i = 1 from ht,Complex.one_re]
  change (ρ * cfc log (StrongSubadditivity.diagR (gibbs e 1 1))).trace.re = _
  rw [on_diagonal]
  simp only [StrongSubadditivity.diagR,Matrix.trace,diag_apply,mul_diagonal,
    Function.comp_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,hlog,energy,meanEnergy]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,htr,one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A real trace formula whose coercion is the library's extended-valued D. -/
def divergence (ρ σ : Matrix B B ℂ) :=
  (ρ * (cfc log ρ - cfc log σ)).trace.re

theorem bath_divergence (E : B → ℝ) (β : ℝ) {ρ : Matrix B B ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    relativeEntropy ρ (bath E β) = ↑(divergence ρ (bath E β)) ∧
    0 ≤ divergence ρ (bath E β) ∧
    (divergence ρ (bath E β) = 0 ↔ ρ = bath E β) ∧
    β * (energy E ρ - energy E (bath E β)) =
      vonNeumann 1 ρ - vonNeumann 1 (bath E β) + divergence ρ (bath E β) := by
  obtain ⟨hq,hs⟩ := thermal E β
  have he : relativeEntropy ρ (bath E β) = ↑(divergence ρ (bath E β)) :=
    of_support (full_support E β hp)
  refine ⟨he,?_,?_,?_⟩
  · have h := RelativeEntropy.nonneg hp hq ht hs
    rwa [he,← EReal.coe_zero,EReal.coe_le_coe_iff] at h
  · have h := RelativeEntropy.eq_zero_iff hp hq ht hs
    rwa [he,← EReal.coe_zero,EReal.coe_eq_coe_iff] at h
  · rw [divergence,Matrix.mul_sub ρ,trace_sub,Complex.sub_re,vonNeumann,vonNeumann,
      cross_entropy E β ht,cross_entropy E β hs]
    ring

def after (U : unitaryGroup (A × B) ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :=
  U.val * ρ * star U.val

/-- The term for pre-existing correlations has the opposite sign from the
term for the correlations created in the output. No product input is required. -/
theorem balance (E : B → ℝ) (β : ℝ) {ρ : Matrix (A × B) (A × B) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hb : ptraceA ρ = bath E β)
    (U : unitaryGroup (A × B) ℂ) :
    let σ := after U ρ
    β * (energy E (ptraceA σ) - energy E (ptraceA ρ)) =
      vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ) +
        (mutualInfo σ - mutualInfo ρ) + divergence (ptraceA σ) (bath E β) ∧
    relativeEntropy (ptraceA σ) (bath E β) = ↑(divergence (ptraceA σ) (bath E β)) := by
  intro σ
  have ho := Capacity.unitary_keeps_states U.val ρ (Unitary.coe_star_mul_self U) hp ht
  have hσ : σ.PosSemidef := ho.1
  have tr : σ.trace = 1 := ho.2.1
  have hu : vonNeumann 1 σ = vonNeumann 1 ρ := vonNeumann_unitary 1 hp U
  obtain ⟨he,_,_,hc⟩ := bath_divergence E β (ptraceA_posSemidef hσ)
    ((ptraceA_trace σ).trans tr)
  refine ⟨?_,he⟩
  rw [mutualInfo,mutualInfo,hb,hu,hc]
  ring

/-- Sharpness requires both the absence of final correlations and an
unchanged bath. The statement covers arbitrary unitary interactions. -/
theorem sharp (E : B → ℝ) (β : ℝ) {ρ : Matrix (A × B) (A × B) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hb : ptraceA ρ = bath E β)
    (hind : ρ = ptraceB ρ ⊗ₖ ptraceA ρ) (U : unitaryGroup (A × B) ℂ) :
    let σ := after U ρ
    let scaledHeat := β * (energy E (ptraceA σ) - energy E (ptraceA ρ))
    let drop := vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ)
    drop ≤ scaledHeat ∧
    (scaledHeat = drop ↔ σ = ptraceB σ ⊗ₖ ptraceA σ ∧ ptraceA σ = ptraceA ρ) := by
  intro σ scaledHeat drop
  have ho := Capacity.unitary_keeps_states U.val ρ (Unitary.coe_star_mul_self U) hp ht
  have hσ : σ.PosSemidef := ho.1
  have tr : σ.trace = 1 := ho.2.1
  have hz : mutualInfo ρ = 0 := sub_eq_zero.mpr
    ((vonNeumann_subadd_eq_iff 1 one_pos hp ht).mpr hind).symm
  have hi : 0 ≤ mutualInfo σ := sub_nonneg.mpr (vonNeumann_subadd 1 one_pos hσ tr)
  have hie : mutualInfo σ = 0 ↔ σ = ptraceB σ ⊗ₖ ptraceA σ := by
    rw [mutualInfo,sub_eq_zero,eq_comm,vonNeumann_subadd_eq_iff 1 one_pos hσ tr]
  obtain ⟨_,hd,hde,_⟩ := bath_divergence E β (ptraceA_posSemidef hσ)
    ((ptraceA_trace σ).trans tr)
  have he : scaledHeat = drop + (mutualInfo σ - mutualInfo ρ) +
      divergence (ptraceA σ) (bath E β) := (balance E β hp ht hb U).1
  rw [hz,sub_zero] at he
  refine ⟨by linarith only [he,hi,hd],?_⟩
  rw [← hie,hb,← hde]
  constructor
  · intro h
    constructor <;> linarith only [he,hi,hd,h]
  · rintro ⟨h₁,h₂⟩
    rw [he,h₁,h₂,add_zero,add_zero]

end Theory.HeatBalance
