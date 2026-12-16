import FromAxioms.Thermal

/-!
# Passive finite quantum states

Passivity means that arbitrary unitary driving cannot decrease mean energy.
The first variation along the commutator detects coherences between distinct
energies. Swapping two basis vectors then tests the order of the populations.
-/
namespace FromAxioms.Passivity
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {H ρ : Matrix I I ℂ}

def Passive (H ρ : Matrix I I ℂ) :=
  ∀ U : Matrix I I ℂ, Uᴴ * U = 1 →
    (H * ρ).trace.re ≤ (H * (U * ρ * Uᴴ)).trace.re

theorem commute (h : Passive H ρ) (hh : H.IsHermitian) (hp : ρ.IsHermitian) :
    Commute H ρ := by
  let +nondep : NormedAlgebra ℚ (Matrix I I ℂ) := .restrictScalars ℚ ℂ _
  let K := H * ρ - ρ * H
  have adj : Kᴴ = ρ*H-H*ρ := by
    unfold K
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hh.eq,hp.eq]
  have sk : star K = -K := adj.trans (neg_sub _ _).symm
  let z := fun t : ℝ => exp (t • K) * ρ * exp (t • (-K))
  let f := fun t => (H * z t).trace.re
  have zero : z 0 = ρ := by simp [z]
  have minimal : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have e : exp (t • K) ∈ unitary (Matrix I I ℂ) :=
      exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff]; simp [sk])
    have eq : exp (t • (-K)) = (exp (t • K))ᴴ := by
      change _ = star (exp _)
      rw [star_exp,star_smul,star_trivial,sk]
    change (H * z 0).trace.re ≤ (H * z t).trace.re
    rw [zero]
    unfold z
    rw [eq]
    exact h _ (Unitary.star_mul_self_of_mem e)
  have dz : HasDerivAt z (K*ρ-ρ*K) 0 := by
    refine (((hasDerivAt_exp_smul_const K (0:ℝ)).mul_const ρ).mul
      (hasDerivAt_exp_smul_const (-K) (0:ℝ))).congr_deriv ?_
    simp [sub_eq_add_neg]
  let L := Complex.reCLM.comp (traceLinearMap I ℝ ℂ).toContinuousLinearMap
  have df : HasDerivAt f (H * (K*ρ-ρ*K)).trace.re 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (dz.const_mul H)
  have tr : (Kᴴ * K).trace = (H * (K*ρ-ρ*K)).trace := by
    conv_rhs => rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc H K,
      ← Matrix.mul_assoc H ρ, trace_mul_cycle H K ρ]
    rw [adj, Matrix.sub_mul, trace_sub]
  have hpos := posSemidef_conjTranspose_mul_self K
  have hk : Kᴴ * K = 0 := hpos.trace_eq_zero_iff.mp (Complex.ext
    (by rw [tr]; exact minimal.hasDerivAt_eq_zero df)
    (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm)
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hk)

def diagR (p : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (p i : ℂ))

theorem mean (E : I → ℝ) (X : Matrix I I ℂ) :
    (diagR E * X).trace.re = ∑ i, E i * (X i i).re := by
  simp [trace,diagR,Complex.re_sum]

theorem ordered {E : I → ℝ} (h : Passive (diagR E) ρ)
    (i j : I) (lt : E i < E j) : (ρ j j).re ≤ (ρ i i).re := by
  let e := Equiv.swap i j
  let U := (1 : Matrix I I ℂ).submatrix e (Equiv.refl I)
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix,conjTranspose_one, submatrix_mul_equiv,
      Matrix.one_mul,submatrix_one_equiv]
  have eq : U * ρ * Uᴴ = ρ.submatrix e e := by
    unfold U
    rw [one_submatrix_mul,conjTranspose_submatrix,conjTranspose_one,mul_submatrix_one]
    rfl
  have b := h U hu
  rw [eq,mean,mean] at b
  let p := fun k => (ρ k k).re
  have hij : i ≠ j := ne_of_apply_ne E lt.ne
  have diff (k : I) : E k * (ρ.submatrix e e k k).re = E k * (ρ k k).re +
      (if k = i then E i * (p j - p i) else 0) + (if k = j then E j * (p i - p j) else 0) := by
    by_cases a : k = i
    · subst k; simp [p,e,hij]; ring
    by_cases c : k = j
    · subst k; simp [p,e,hij.symm]; ring
    simp [e, Equiv.swap_apply_of_ne_of_ne a c, a,c]
  simp only [diff,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at b
  change p j ≤ p i
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [b]

end
end FromAxioms.Passivity
