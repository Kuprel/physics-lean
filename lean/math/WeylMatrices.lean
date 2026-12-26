import math.ChoiRank

/-!
# Shift and phase matrices at every finite dimension

Use the additive character of the cyclic group of order n. There is no
primality or power-of-two restriction. The Choi matrix of the average
is a multiple of the identity, giving both exact depolarization and
a sharp lower bound on the number of single-operator branches.
-/
namespace Theory.WeylMatrices
noncomputable section
open Matrix QuantumCode QuantumChannels Choi
open scoped ComplexOrder

section Trace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "M" => Matrix ι ι ℂ

def erase (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℂ) : Choi.Map ι ι where
  toFun X := (a * X.trace) • (1 : Matrix ι ι ℂ)
  map_add' X Y := by rw [trace_add,mul_add,add_smul]
  map_smul' c X := by
    simp only [trace_smul,smul_eq_mul,RingHom.id_apply,smul_smul]
    rw [mul_left_comm]

theorem erase_matrix (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℂ) :
    Choi.matrix (erase ι a) = a • 1 := by
  have tr (x y : ι) : (single x y (1 : ℂ)).trace = if x = y then 1 else 0 := by
    simpa [Matrix.one_apply,eq_comm] using trace_mul_single (1 : Matrix ι ι ℂ) x y (1 : ℂ)
  ext ⟨x,i⟩ ⟨y,j⟩
  change ((a * (single x y (1 : ℂ)).trace) • (1 : Matrix ι ι ℂ)) i j = _
  by_cases hx : x = y <;> by_cases hi : i = j <;>
    simp [tr,hx,hi,Matrix.one_apply]

/-- An exact nonzero multiple of trace times the identity needs at
least d² Kraus operators, even if the family has repetitions. -/
theorem erase_lower {a : ℂ} (ha : a ≠ 0) (K : κ → M)
    (eq : ∀ X, evolve K X = (a * X.trace) • (1 : M)) :
    Fintype.card ι ^ 2 ≤ Fintype.card κ := by
  have op : erase ι a = operation K := LinearMap.ext fun X => (eq X).symm
  have lb := Choi.lower K op
  have hu : IsUnit (a • (1 : Matrix (ι × ι) (ι × ι) ℂ)) := by
    have r : (a • (1 : Matrix (ι × ι) (ι × ι) ℂ)) * (a⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ ha,one_smul]
    exact ⟨⟨_,_,r,mul_eq_one_comm.mp r⟩,rfl⟩
  rw [erase_matrix,rank_of_isUnit _ hu,Fintype.card_prod,← sq] at lb
  exact lb

end Trace

abbrev Index (n : ℕ) := ZMod n × ZMod n
abbrev Square (n : ℕ) := Matrix (ZMod n) (ZMod n) ℂ
variable {n : ℕ} [NeZero n]

/-- Translation by the first index and multiplication by a character
specified by the second. -/
def op (j : Index n) : Square n :=
  Matrix.of fun x y => if x = y + j.1 then ZMod.stdAddChar (j.2 * y) else 0

theorem op_zero (n : ℕ) [NeZero n] : op (0 : Index n) = 1 := by
  ext a b
  simp [op,Matrix.one_apply]

private theorem character (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj]
  · rfl
  · rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem unitary (j : Index n) : (op j)ᴴ * op j = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (a+j.1)]
  · by_cases h : a = b
    · subst b
      simp only [op,conjTranspose_apply,of_apply,ite_eq_left,one_apply_eq]
      rw [character,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
    · simp [op,h,Matrix.one_apply]
  · intro i _ hi; simp [op,hi]
  · simp

/-- Orthogonality of the n² matrix entries as coefficient functions
on the shift and phase indices. -/
theorem coefficients (a b c d : ZMod n) :
    ∑ j : Index n, op j a b * star (op j c d) =
      if (a,b) = (c,d) then (n : ℂ) else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (a-b)]
  · have aux : a = b+(a-b) := by abel
    by_cases e : c = d + (a-b)
    · simp only [op,of_apply,ite_eq_left aux,ite_eq_left e,character,← AddChar.map_add_eq_mul,
        ← sub_eq_add_neg,← mul_sub,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
      by_cases h : b = d
      · subst d; rw [← aux] at e; subst c; simp [ZMod.card]
      · simp [h,sub_ne_zero.mpr h]
    · have ne : (a,b) ≠ (c,d) := by
        rintro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact e aux
      simp [op,e,ne]
  · intro j _ hj
    have ne : a ≠ b+j := by intro he; apply hj; rw [he]; abel
    simp [op,ne]
  · simp

/-- Forgetting the two indices averages every matrix to a scalar. -/
theorem twirl (X : Square n) :
    evolve (op (n := n)) X = ((n : ℂ) * X.trace) • (1 : Square n) := by
  have eq : operation (op (n := n)) = erase (ZMod n) n := by
    apply Choi.injective
    rw [Choi.factor,erase_matrix]
    ext ⟨b,a⟩ ⟨d,c⟩
    rw [Matrix.mul_apply]
    change (∑ j : Index n, op j a b * star (op j c d)) = _
    rw [coefficients]
    simp [Matrix.one_apply,and_comm]
  exact DFunLike.congr_fun eq X

end
end Theory.WeylMatrices
