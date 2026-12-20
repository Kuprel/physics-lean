import math.SeaSingleParticle
import math.OscillatorUnitary

/-!
# Single particles from the orthogonal projection of a matrix trace

The multi-trace space and the projection are specified entirely on
the matrix side. Their images can be computed in the particle model
by the independently normalized Slater determinants.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Submodule CompletedFock
open scoped InnerProductSpace
variable {p n : ℕ} [NeZero n]

def productState (n : ℕ) [NeZero n] (ks : List ℕ) :=
  matrixVector n ⟨tracesFor n ks,tracesFor_mem ks⟩

def multi (n p : ℕ) [NeZero n] := span ℂ
  {v | ∃ ks : List ℕ, allowedParts (p-1) ks ∧ ks.sum = p ∧ productState n ks = v}

local instance complement_projection : (multi n p).orthogonal.HasOrthogonalProjection :=
  HasOrthogonalProjection.ofCompleteSpace _

/-- Orthogonal projection onto the complement of all lower trace products. -/
def single (n p : ℕ) [NeZero n] : MatrixSpace n :=
  (multi n p)ᗮ.starProjection (productState n [p])

theorem product_image (ks : List ℕ) :
    (unitary n (productState n ks)).val = unitFactor n • embed (parts n ks) := by
  rw [productState,unitary_apply,← restrict_parts]
  rfl

theorem multi_image {q : Poly (Fin n)} (hq : q ∈ plural n p) :
    ∃ v ∈ multi n p, (unitary n v).val = unitFactor n • embed q := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨ks,hks,e,rfl⟩ := h
    exact ⟨_,subset_span ⟨ks,hks,e,rfl⟩,product_image ks⟩
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨v,hv,ev⟩ := a
    obtain ⟨w,hw,e⟩ := b
    exact ⟨v+w,add_mem hv hw,by rw [map_add,Submodule.coe_add,ev,e,map_add,smul_add]⟩
  | smul c _ _ a =>
    obtain ⟨v,hv,e⟩ := a
    exact ⟨c • v,(multi _ _).smul_mem _ hv,
      by rw [map_smul,Submodule.coe_smul_of_tower,e,map_smul,smul_comm]⟩

theorem raw_above (h : n < p) : productState n [p] ∈ multi n p := by
  obtain ⟨v,hv,e⟩ := multi_image (above_rank h)
  rwa [show productState n [p] = v from (unitary n).injective
    (Subtype.ext ((product_image [p]).trans e.symm))]

theorem projected_zero (h : productState n [p] ∈ multi n p) : single n p = 0 := by
  unfold single
  apply eq_starProjection_of_mem_orthogonal (zero_mem _)
  rw [sub_zero]
  exact (multi n p).le_orthogonal_orthogonal h

theorem single_above (h : n < p) : single n p = 0 := projected_zero (raw_above h)

def wave (h : 1 < p) (hp : p ≤ n) : ParticleSpace n :=
  particleVector n ⟨normalized n p,normalized_mem h hp⟩

omit [NeZero n] in
theorem wave_val (h : 1 < p) (hp : p ≤ n) :
    (wave h hp).val = unitFactor n • embed (normalized n p) := rfl

theorem wave_orthogonal (h : 1 < p) (hp : p ≤ n) :
    (unitary n).symm (wave h hp) ∈ (multi n p)ᗮ := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ks,hks,e,rfl⟩ := hu
    rw [← (unitary n).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
    change ⟪(unitary n (productState n ks)).val,(wave h hp).val⟫_ℂ = 0
    rw [product_image,wave_val,inner_smul_left,inner_smul_right,
      normalized_pair h hp (subset_span ⟨ks,hks,e,rfl⟩),mul_zero,mul_zero]
  | zero => exact inner_zero_left _
  | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
  | smul _ _ _ a => rw [inner_smul_left,a,mul_zero]

theorem wave_residue (h : 1 < p) (hp : p ≤ n) :
    productState n [p] - (unitary n).symm (wave h hp) ∈ multi n p := by
  obtain ⟨v,hv,e⟩ := multi_image (subtraction h hp)
  suffices productState n [p] - (unitary n).symm (wave h hp) = v by rwa [this]
  apply (unitary n).injective
  apply Subtype.ext
  rw [map_sub,LinearIsometryEquiv.apply_symm_apply,Submodule.coe_sub,
    product_image,wave_val,e,map_sub,smul_sub]

theorem single_image (h : 1 < p) (hp : p ≤ n) :
    unitary n (single n p) = wave h hp := by
  have e : single n p = (unitary n).symm (wave h hp) :=
    eq_starProjection_of_mem_orthogonal (wave_orthogonal h hp)
      ((multi n p).le_orthogonal_orthogonal (wave_residue h hp))
  rw [e,LinearIsometryEquiv.apply_symm_apply]

end
end Theory.MatrixOscillator.Slater
