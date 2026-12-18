import math.Measurement
import math.QuantumChannels

/-!
# Relative entropy of a pinching and comparison of reference operators

The order comparison uses the variational expression for relative entropy.
In particular, neither input has to be invertible.
-/
namespace Theory
open Matrix RelativeEntropy StrongSubadditivity MeasureTheory Shannon Measurement QuantumChannels
open scoped ComplexOrder
noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I]
  {ρ σ τ : Matrix N N ℂ}

/-- Increasing the second argument decreases extended relative entropy.
The comparison includes positive operators of different traces. -/
theorem RelativeEntropy.antitone_right (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hτ : τ.PosSemidef) (h : (τ - σ).PosSemidef) :
    relativeEntropy ρ τ ≤ relativeEntropy ρ σ := by
  by_cases hs : Supported ρ σ
  · have ht : Supported ρ τ := by
      intro E he hz
      apply hs E he
      have a := (Capacity.trace_mul_posSemidef_nonneg _ _ h he).1
      rw [sub_mul,trace_sub,Complex.sub_re,hz,sub_nonneg] at a
      exact le_antisymm a (Capacity.trace_mul_posSemidef_nonneg _ _ hσ he).1
    obtain ⟨f,hf,ef,mf⟩ := variational hρ hσ hs
    obtain ⟨g,hg,eg,mg⟩ := variational hρ hτ ht
    rw [ef,eg,EReal.coe_le_coe_iff]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg hf ?_
    intro t ht
    obtain ⟨X,hX⟩ := (mg t ht).1
    have a := (Capacity.trace_mul_posSemidef_nonneg _ _ h
      (posSemidef_conjTranspose_mul_self X)).1
    rw [sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at a
    apply le_of_mul_le_mul_left _ ht.1
    rw [← hX]
    refine le_trans ?_ ((mf t ht).2 (Set.mem_range_self X))
    unfold quadraticTest
    exact sub_le_sub le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left a ht.1.le))
  · rw [top_iff.mpr hs]
    exact le_top

namespace Pinching
variable {P : I → Matrix N N ℂ} (h : Projective P)
include h

theorem trace (ρ : Matrix N N ℂ) : (evolve P ρ).trace = ρ.trace := by
  rw [evolve,trace_sum]
  exact Locc.trace_kraus_rect _ _ h.normalized

theorem block (ρ : Matrix N N ℂ) (i : I) :
    P i * evolve P ρ = P i * ρ * P i := by
  classical
  rw [evolve,Matrix.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.idem,(h.hermitian i).eq]
  · intro j _ ne
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.orthogonal _ _ ne.symm,zero_mul,zero_mul]
  · simp

theorem commutes (hρ : ρ.PosSemidef) (i : I) : Commute (evolve P ρ) (P i) := by
  have e := congrArg conjTranspose (block h ρ i)
  rw [conjTranspose_mul,(evolve_pos P hρ).isHermitian.eq,(h.hermitian i).eq,
    conjTranspose_mul,conjTranspose_mul,(h.hermitian i).eq,hρ.isHermitian.eq,
    ← Matrix.mul_assoc] at e
  exact e.trans (block h ρ i).symm

theorem support (hρ : ρ.PosSemidef) : Supported ρ (evolve P ρ) := by
  rw [supported_iff_kernel hρ (evolve_pos P hρ)]
  intro v hv
  have z (i : I) : ρ *ᵥ (P i *ᵥ v) = 0 := by
    apply (hρ.dotProduct_mulVec_zero_iff _).mp
    rw [star_mulVec,(h.hermitian i).eq,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
      ← block h,← mulVec_mulVec,hv,mulVec_zero,dotProduct_zero]
  have a := congrArg (fun A : Matrix N N ℂ => ρ *ᵥ (A *ᵥ v)) h.complete
  simpa only [sum_mulVec,mulVec_sum,z,Finset.sum_const_zero,one_mulVec] using a.symm

theorem fixed_pull (T : Matrix N N ℂ) (hc : ∀ i, Commute T (P i)) : pull P T = T := by
  simp only [pull,fun i => (h.hermitian i).eq,Matrix.mul_assoc,fun i => (hc i).eq]
  simp only [← Matrix.mul_assoc,h.idem,← Matrix.sum_mul,h.complete,Matrix.one_mul]

theorem relative (hρ : ρ.PosSemidef) :
    relativeEntropy ρ (evolve P ρ) = ↑(vonNeumann 1 (evolve P ρ) - vonNeumann 1 ρ) := by
  have e := pairing P ρ (cfc Real.log (evolve P ρ))
  rw [fixed_pull h _ (fun i => (commutes h hρ i).cfc_real _)] at e
  rw [of_support (support h hρ),mul_sub,trace_sub,Complex.sub_re,vonNeumann,vonNeumann,e]
  congr 1
  ring

end Pinching
end
end Theory
