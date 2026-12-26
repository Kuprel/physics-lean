import math.ChiralPacket
import math.ScalarDictionary

/-!
# Orthogonal projection of the interior evaluation vector

Project onto the whole capped sector, including its multiparticle
states. The projection of an evaluation vector is exactly the
finite sum of its allowed single-particle components.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MatrixOscillator.TraceBasis BosonLevels OccupationEmbedding Submodule
open scoped InnerProductSpace ComplexConjugate

def retained (n : ℕ) (j : Mode n) := oneBulk n (some j)

def finitePacket (n : ℕ) (z : ℂ) : Capped n :=
  ∑ j : Mode n, component n z j.val • retained n j

theorem retained_value {n : ℕ} (j : Mode n) :
    (retained n j).val = basis (oneIndex j.val) := rfl

theorem orthogonal (n : ℕ) : Orthonormal ℂ (retained n) := by
  constructor
  · intro j
    exact BosonLevels.orthonormal.1 (oneIndex j.val)
  · intro j l h
    exact BosonLevels.orthonormal.2 (show oneIndex j.val ≠ oneIndex l.val from
      fun e => h (Fin.ext (oneIndex.injective e)))

theorem retained_at {n : ℕ} (j : Mode n) (z : ℂ) :
    (finitePacket n z).val (oneIndex j.val) = component n z j.val := by
  rw [← read_basis,finitePacket,Submodule.coe_sum,inner_sum,Finset.sum_eq_single j]
  · rw [Submodule.coe_smul,retained_value,inner_smul_right,
      orthonormal_iff_ite.mp BosonLevels.orthonormal,ite_eq_left rfl,mul_one]
  · intro i _ h
    have ne : oneIndex j.val ≠ oneIndex i.val := fun a => h (Fin.ext (oneIndex.injective a.symm))
    rw [Submodule.coe_smul,retained_value,inner_smul_right,BosonLevels.orthonormal.2 ne,mul_zero]
  · simp

theorem zero_off {n : ℕ} (z : ℂ) {x : Occupation} (h : x ∉ Set.range oneIndex) :
    (finitePacket n z).val x = 0 := by
  rw [← read_basis,finitePacket,Submodule.coe_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  have e : x ≠ oneIndex j.val := fun a => h ⟨j.val,a.symm⟩
  rw [Submodule.coe_smul,retained_value,inner_smul_right,BosonLevels.orthonormal.2 e,mul_zero]

theorem enough {n : ℕ} {p : Point} (hp : Inside p) (v : Capped n) (x : Occupation)
    (hx : v.val x ≠ 0) : (finitePacket n (disk p)).val x = packet n hp x := by
  by_cases h : x ∈ Set.range oneIndex
  · obtain ⟨j,rfl⟩ := h
    have k0 : primary j ∈ (oneIndex j).support := by simp [oneIndex]
    have b := (v.property _ hx _ k0).2
    rw [allowed,primary_k] at b
    rw [packet,embed_apply,hit]
    exact retained_at (n := n) ⟨j,by omega⟩ _
  rw [zero_off _ h,packet,embed_apply,miss _ _ h]

theorem projection (n : ℕ) {p : Point} (hp : Inside p) :
    (Capped n).orthogonalProjectionOnto (packet n hp) = finitePacket n (disk p) := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪v.val,packet n hp⟫_ℂ = ⟪v.val,(finitePacket n (disk p)).val⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  by_cases hx : v.val x = 0
  · rw [hx,inner_zero_left,inner_zero_left]
  rw [enough hp v x hx]

end
end Theory.KaluzaKlein
