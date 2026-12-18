import math.WickTensors

/-!
# Normalized bosonic packet words

The vacuum has norm one. On the n-particle sector the unnormalized
symmetrization is divided by the square root of n factorial. Its Gram
matrix counts all bijections of slots and vanishes across grades.
-/
namespace Theory.Ruelle
open DiagonalEnergy ExchangeSpace FockSlices FockInsertion WordTensor
open scoped InnerProductSpace ComplexConjugate
noncomputable section

abbrev Bose (M : Type*) := ↥(sector M 1)

variable {M I : Type*} (v : I → Space M)

def weight (n : ℕ) : ℂ := (Real.sqrt n.factorial : ℂ)

theorem weight_ne (n : ℕ) : weight n ≠ 0 := by
  have hp := Nat.factorial_pos n
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp)).ne'

theorem weight_real (n : ℕ) : conj (weight n) = weight n := by simp [weight]

theorem weight_sq (n : ℕ) : weight n ^ 2 = (n.factorial : ℂ) := by
  unfold weight
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

def bose (l : List I) : Bose M :=
  (weight l.length)⁻¹ • (⟨sym v l, exchanged v l⟩ : Bose M)

theorem bose_pair (l : List I) (x : Bose M) :
    ⟪bose v l, x⟫_ℂ = weight l.length * ⟪tensor (l.map v), x.val⟫_ℂ := by
  change ⟪(weight l.length)⁻¹ • sym v l, x.val⟫_ℂ = _
  rw [inner_smul_left, map_inv₀, weight_real]
  rw [sym_pair v l x.property, ← weight_sq, sq, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (weight_ne _), one_mul]

theorem different_lengths {l r : List I} (hne : l.length ≠ r.length) :
    ⟪tensor (l.map v), sym v r⟫_ℂ = 0 := by
  apply (lp.hasSum_inner (𝕜 := ℂ) (tensor (l.map v)) (sym v r)).unique
  apply (hasSum_zero (β := List M) (α := ℂ)).congr_fun
  intro w
  by_cases h : w.length = r.length
  · rw [length_support _ w (by rw [List.length_map, h]; exact Ne.symm hne), inner_zero_left]
  · rw [sym_pure _ _ _ h, inner_zero_right]

theorem bose_gram (l r : List I) : ⟪bose v l, bose v r⟫_ℂ = wick v l r := by
  rw [bose_pair, ← paired]
  change weight l.length * ⟪tensor (l.map v), (weight r.length)⁻¹ • sym v r⟫_ℂ = _
  rw [inner_smul_right]
  by_cases h : l.length = r.length
  · rw [h, ← mul_assoc, mul_inv_cancel₀ (weight_ne _), one_mul]
  · rw [different_lengths v h, mul_zero, mul_zero]

end
end Theory.Ruelle
