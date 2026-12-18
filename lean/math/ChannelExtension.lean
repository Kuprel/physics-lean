import math.QuantumChannels
import math.EntropyRigidity

/-!
# From tests on states to all input matrices

Let F be a channel and G a complex linear map. If G agrees whenever
two states give the same F-output, that property holds for arbitrary
inputs. This also covers off-diagonal blocks of an entangled state.
-/
namespace Theory.QuantumChannels
noncomputable section
open Matrix TraceDistance
open scoped ComplexOrder

variable {N M K : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  {F : Matrix N N ℂ →ₗ[ℂ] Matrix M M ℂ} {G : Matrix N N ℂ →ₗ[ℂ] Matrix K K ℂ}

theorem IsChannel.adjoint (h : IsChannel F) (T : Matrix N N ℂ) : F Tᴴ = (F T)ᴴ := by
  obtain ⟨L,_,e⟩ := h.kraus
  rw [e,e]
  simp only [evolve,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem extend_agreement (h : IsChannel F)
    (basis : ∀ P Q : Matrix N N ℂ, P.PosSemidef → P.trace = 1 →
      Q.PosSemidef → Q.trace = 1 → F P = F Q → G P = G Q)
    {ρ σ : Matrix N N ℂ} (e : F ρ = F σ) : G ρ = G σ := by
  have positive (P Q : Matrix N N ℂ) (hp : P.PosSemidef) (hq : Q.PosSemidef)
      (eq : F P = F Q) : G P = G Q := by
    have t : Q.trace = P.trace := by rw [← h.tp Q,← h.tp P,eq]
    by_cases z : P.trace = 0
    · rw [zero_of_trace hp z,zero_of_trace hq (t.trans z)]
    have ht : (P.trace.re : ℂ) = P.trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2
    have pos : 0 < P.trace.re := ((Complex.nonneg_iff.mp hp.trace_nonneg).1).lt_of_ne
      (fun hz => z (by rw [← ht,← hz,Complex.ofReal_zero]))
    have norm (T : Matrix N N ℂ) (tr : T.trace = P.trace) :
        ((P.trace.re)⁻¹ • T).trace = 1 := by
      rw [trace_smul,tr,Complex.real_smul,Complex.ofReal_inv,ht,inv_mul_cancel₀ z]
    have a := basis _ _ (hp.smul (inv_nonneg.mpr pos.le)) (norm P rfl)
      (hq.smul (inv_nonneg.mpr pos.le)) (norm Q t)
      (by rw [F.map_smul_of_tower,F.map_smul_of_tower,eq])
    rw [G.map_smul_of_tower,G.map_smul_of_tower] at a
    exact smul_right_injective _ (inv_ne_zero pos.ne') a
  have hermitian (T : Matrix N N ℂ) (ht : F T = 0) : G T + G Tᴴ = 0 := by
    let Q : Matrix N N ℂ := 1 + Tᴴ * T
    have q : Q.PosSemidef := PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)
    have decomp : (1 + T)ᴴ * (1 + T) = Q + (T + Tᴴ) := by
      simp only [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
        Matrix.one_mul,Matrix.mul_one]
      unfold Q
      abel
    have p := posSemidef_conjTranspose_mul_self (1 + T)
    rw [decomp] at p
    have he := positive _ _ p q (by rw [map_add,map_add F T,h.adjoint,ht,conjTranspose_zero,
      add_zero,add_zero])
    rw [map_add,map_add G T] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  let T := ρ - σ
  have ht : F T = 0 := by rw [show T = ρ - σ from rfl,map_sub,e,sub_self]
  have a := hermitian T ht
  have b := hermitian (Complex.I • T) (by rw [map_smul,ht,smul_zero])
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,map_neg,map_smul,
    map_smul,← sub_eq_add_neg,← smul_sub] at b
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
  rw [← eq,← two_smul ℂ] at a
  have hz := (smul_eq_zero.mp a).resolve_left (by norm_num : (2:ℂ) ≠ 0)
  exact sub_eq_zero.mp ((map_sub G ρ σ).symm.trans hz)

end
end Theory.QuantumChannels
