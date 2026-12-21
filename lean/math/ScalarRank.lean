import math.SingletRank
import math.ScalarFamily

/-!
# Rank expansion for normalized coincident pairs

The factor 2^(-k) is forced by the two possible contractions of
a quadratic insertion. Scalar modes enter only through their kernel.
-/
namespace Theory.ScalarPacking
noncomputable section
set_option autoImplicit false
open SingletLoops BosonPermanent SingletLeading Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {x : I → H} {u : I → K}
  {k : ℕ} (p q : Fin k → I)

theorem twice_weight {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (k : ℕ) (a b : L) :
    ⟪weight 2 ^ k • a,weight 2 ^ k • b⟫_ℂ = (2:ℂ)⁻¹ ^ k * ⟪a,b⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_pow,← mul_pow,weight_sq]
  norm_num

def normalized (x : I → H) (p q : Fin k → I) (D : ℕ) :=
  ⟪ScalarFamily.field D x ⟨k,p⟩,ScalarFamily.field D x ⟨k,q⟩⟫_ℂ

def correctionCoeff (x : I → H) (p q : Fin k → I) (j : ℕ) :=
  (2:ℂ)⁻¹ ^ k * coefficient (twice x p) (twice x q) j

theorem finite (D : ℕ) :
    normalized x p q D =
      (2:ℂ)⁻¹ ^ k * ⟪scaled D (twice x p),scaled D (twice x q)⟫_ℂ := by
  rw [normalized,ScalarFamily.field,ScalarFamily.field,← SingletFamilies.matching,← twice_weight]
  simp only [SingletFamilies.collective,ScalarFamily.normalization,mul_pow,scaled,smul_smul]
  rfl

theorem adS_scalar (b : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2) :
    correctionCoeff x p q 0 = ⟪sym (u ∘ p),sym (u ∘ q)⟫_ℂ := by
  rw [correctionCoeff,SingletLoops.free,← scalar b,twice_weight,leading,leading,sym_inner]

theorem expansion (x : I → H) (h : ℕ) :
    Tendsto (fun N : ℕ => (N:ℂ)^(2*h) * (normalized x p q (N^2-1) -
      ∑ j ∈ Finset.range (h+1), correctionCoeff x p q j / (N:ℂ)^(2*j))) atTop (𝓝 0) := by
  have t := (SingletLoops.expansion (twice x p) (twice x q) h).const_mul ((2:ℂ)⁻¹ ^ k)
  rw [mul_zero] at t
  refine t.congr fun N => ?_
  rw [finite]
  simp only [correctionCoeff,mul_div_assoc,← Finset.mul_sum,gram]
  ring

theorem leading_correction (b : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2) :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * (normalized x p q (N^2-1) -
      ⟪sym (u ∘ p),sym (u ∘ q)⟫_ℂ)) atTop (𝓝 (correctionCoeff x p q 1)) := by
  have t := (first_correction (twice x p) (twice x q)).const_mul ((2:ℂ)⁻¹ ^ k)
  refine t.congr fun N => ?_
  rw [finite,← adS_scalar p q b,correctionCoeff,SingletLoops.free,gram]
  ring

end
end Theory.ScalarPacking
