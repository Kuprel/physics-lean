import math.MeasurementMixtures

/-!
# Factoring a unitary into three ray stabilizers

Given two distinct coordinate vectors in dimension at least three,
one may factor any unitary as a product of three unitaries fixing
alternately the first, the second and the first coordinate ray.
The construction uses a third coordinate and equality of Gram matrices.
-/
namespace Theory.RayFactorization
noncomputable section
open Matrix KadisonWigner UnitaryActions
open scoped ComplexOrder

variable {n : ℕ} {i j k : Fin n}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => Fin n → ℂ

/-- Use a square Gram matrix by repeating the second column. -/
private def columns (i : Fin n) (x : V) : M :=
  Matrix.of fun a b => if b = i then (Pi.single i 1 : V) a else x a

private theorem col (i l : Fin n) (x : V) :
    (columns i x).col l = if l = i then Pi.single i 1 else x := by
  funext a
  by_cases h : l = i <;> simp [Matrix.col,columns,h]

private theorem entry (A : M) (l m : Fin n) :
    (Aᴴ * A) l m = star (A.col l) ⬝ᵥ (A.col m) := rfl

theorem fix_and_turn (ne : i ≠ j) {x y : V}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (coord : x i = y i) :
    ∃ A : M, Aᴴ * A = 1 ∧ A *ᵥ Pi.single i 1 = Pi.single i 1 ∧ A *ᵥ x = y := by
  have e : (columns i x)ᴴ * columns i x = (columns i y)ᴴ * columns i y := by
    ext l m
    rw [entry,entry,col,col,col,col]
    split_ifs <;> simp [hx,hy,coord]
  obtain ⟨A,a,h⟩ := MeasurementMixtures.gram e
  have val (l : Fin n) : A *ᵥ (columns i x).col l = (columns i y).col l := by
    rw [← mulVec_single_one,mulVec_mulVec,h,mulVec_single_one]
  exact ⟨A,a,by simpa only [col,ite_true] using val i,
    by simpa only [col,ne.symm,ite_false] using val j⟩

theorem compress (ne : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) {x : V}
    (hx : star x ⬝ᵥ x = 1) :
    ∃ y : V, star y ⬝ᵥ y = 1 ∧ x i = y i ∧ y j = 0 := by
  let z : ℂ := 1 - star (x i) * x i
  have hz : 0 ≤ z := by
    have a := dotProduct_star_self_nonneg (x - Pi.single i (x i))
    simpa [sub_dotProduct,dotProduct_sub,hx,z] using a
  let r : ℂ := ↑(Real.sqrt z.re)
  have eq : star r * r = z := by
    obtain ⟨nonneg,im⟩ := Complex.nonneg_iff.mp hz
    rw [show star r = r from Complex.conj_ofReal _,← sq]
    unfold r
    rw [← Complex.ofReal_pow,Real.sq_sqrt nonneg]
    exact Complex.ext rfl im
  refine ⟨Pi.single i (x i) + Pi.single k r,?_,by simp [ki.symm],
    by simp [ne.symm,kj.symm]⟩
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add]
  simp [ki,ki.symm]
  change star (x i) * x i + star r * r = 1
  rw [eq]
  exact add_sub_cancel _ _

private theorem fixed {A : M} (e : A *ᵥ Pi.single i 1 = Pi.single i 1) :
    conjN A (basisP i) = basisP i := by
  rw [basisP,conjN_ketbra,e]

private theorem inverse_fixed {A : M} (ha : Aᴴ * A = 1)
    (e : A *ᵥ Pi.single i 1 = Pi.single i 1) : conjN Aᴴ (basisP i) = basisP i := by
  simpa only [← conjN_mul,ha,conjN_one] using (congrArg (conjN Aᴴ) (fixed e)).symm

/-- A third coordinate permits the middle factor to fix the second ray. -/
theorem factor (ne : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) {U : M} (hu : Uᴴ * U = 1) :
    ∃ A B C : M, Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ Cᴴ * C = 1 ∧
      conjN A (basisP i) = basisP i ∧ conjN B (basisP j) = basisP j ∧
      conjN C (basisP i) = basisP i ∧ U = A * B * C := by
  let x := U *ᵥ Pi.single i 1
  have hx : star x ⬝ᵥ x = 1 := by
    unfold x
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]
    simp
  obtain ⟨y,hy,coord,off⟩ := compress ne ki kj hx
  obtain ⟨D,d,di,dx⟩ := fix_and_turn ne hx hy coord
  obtain ⟨E,e,ej,ey⟩ := fix_and_turn ne.symm hy (y := Pi.single i 1)
    (by simp) (by simpa [Pi.single_apply,ne.symm] using off)
  refine ⟨Dᴴ,Eᴴ,E * (D * U),adj_unitary d,adj_unitary e,unitary_mul e (unitary_mul d hu),
    inverse_fixed d di,inverse_fixed e ej,fixed ?_,?_⟩
  · rw [← mulVec_mulVec,← mulVec_mulVec]
    exact (congrArg (E *ᵥ ·) dx).trans ey
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,e,one_mul,← Matrix.mul_assoc,d,one_mul]

end
end Theory.RayFactorization
