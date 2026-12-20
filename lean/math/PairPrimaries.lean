import math.TracePairMaps
import math.PairWeights

/-!
# Seed states for the quadratic ladders

Higher projected single traces have zero overlap with the range of
the quadratic raising operator. At charge two the unprojected trace
already is the single particle.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis CompletedFock Submodule
open scoped InnerProductSpace
variable {n p : ℕ}

theorem low_charge (a : Shell n p) (hp : p < 2) : a.val = 0 := by
  ext i
  change a.val i = 0
  by_contra h
  have w : size i ≤ p := (Finsupp.le_weight_of_ne_zero' size h).trans_eq a.property
  unfold size at w
  omega

theorem no_first (a : Shell n 1) : False := by
  have e := a.property
  rw [low_charge a (by decide),charge,map_zero] at e
  contradiction

variable [NeZero n]

theorem vacuum_special (n : ℕ) [NeZero n] : special n 0 = vacuum n :=
  Subtype.ext (special_zero n)

theorem single_orthogonal (hp : 2 < p) (f : singlets n) :
    ⟪matrixVector n (multiply n f),Slater.single n p⟫_ℂ = 0 := by
  rcases le_or_gt p n with h|h
  · rw [← (unitary n).inner_map_map,unitary_apply,Slater.single_image (by omega) h]
    change ⟪unitFactor n • embed (radial (matrixPower n 2 * f.val)),
      unitFactor n • embed (Slater.normalized n p)⟫_ℂ = 0
    rw [radial_mul,restrict_power,Slater.normalized,map_smul,inner_smul_left,
      inner_smul_right,inner_smul_right,Slater.lower_pair (by decide) hp h,
      mul_zero,mul_zero,mul_zero]
  · rw [Slater.single_above h,inner_zero_right]

theorem special_orthogonal (ne : p+2 ≠ 2) (x : Level n p) :
    ⟪create n p x,special n (p+2)⟫_ℂ = 0 := by
  change ⟪(create n p x).val,(special n (p+2)).val⟫_ℂ = 0
  rw [create_val,special_positive (by omega),inner_smul_right,single_orthogonal (by omega),mul_zero]

theorem raw_pair (n : ℕ) [NeZero n] :
    Slater.single n 2 = (create n 0 (vacuum n)).val := by
  have m : Slater.multi n 2 = ⊥ := by
    apply eq_bot_iff.mpr
    apply span_le.mpr
    rintro _ ⟨ks,hks,e,rfl⟩
    cases ks with
    | nil => simp at e
    | cons k ks =>
      have := hks k (by simp)
      omega
  have h : Slater.productState n [2] ∈ (Slater.multi n 2)ᗮ := by simp [m]
  have : (Slater.multi n 2).orthogonal.HasOrthogonalProjection := Slater.complement_projection
  unfold Slater.single
  rw [starProjection_eq_self_iff.mpr h,create_val,vacuum_read,Slater.productState]
  apply congrArg (matrixVector n)
  apply Subtype.ext
  simp [Slater.tracesFor,multiply_val]

end
end Theory.MatrixOscillator.PairMode
