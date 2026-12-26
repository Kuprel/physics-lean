import math.PhasePairs

/-!
# Permuting the coordinate rays

A unitary can permute the coordinate rays with unknown phases. Those
phases cancel when it conjugates a diagonal matrix. If the permutation
is a single cycle, a positive power of the unitary is scalar.
-/
namespace Theory.RayPermutations
noncomputable section
open Matrix KadisonWigner UnitaryActions PhasePairs

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => Equiv.Perm (Fin n)

/-- Only the images of the rank-one projections are specified. -/
structure Moves (A : M) (π : P) : Prop where
  unitary : Aᴴ * A = 1
  ray : ∀ i, conjN A (basisP i) = basisP (π i)

variable {A B : Matrix (Fin n) (Fin n) ℂ} {π σ : Equiv.Perm (Fin n)}

theorem Moves.one : Moves (1 : M) 1 :=
  ⟨by simp,fun _ => conjN_one _⟩

theorem Moves.mul (a : Moves A π) (b : Moves B σ) : Moves (A * B) (π * σ) := by
  refine ⟨unitary_mul a.unitary b.unitary,fun i => ?_⟩
  rw [conjN_mul,b.ray,a.ray,Equiv.Perm.mul_apply]

theorem Moves.pow (a : Moves A π) (m : ℕ) : Moves (A ^ m) (π ^ m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact Moves.one
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem entry_zero {i j k : Fin n} (hu : Aᴴ * A = 1)
    (ray : conjN A (basisP i) = basisP j) (ne : k ≠ j) : A k i = 0 := by
  have e : A * basisP i = basisP j * A := by
    rw [← ray,conjN_apply,Matrix.mul_assoc,hu,mul_one]
  have h := congrArg (fun X : M => X k i) e
  rwa [basisP_eq,basisP_eq,mul_single_apply_same,mul_one,single_mul_apply_of_ne _ _ _ _ _ ne] at h

theorem Moves.diagonal_action (a : Moves A π) (d : Fin n → ℂ) :
    conjN A (diagonal d) = diagonal (d ∘ π.symm) := by
  have e : A * diagonal d = diagonal (d ∘ π.symm) * A := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases h : i = π j
    · simp [h,mul_comm]
    simp [entry_zero a.unitary (a.ray j) h]
  rw [conjN_apply,e,Matrix.mul_assoc,mul_eq_one_comm.mp a.unitary,mul_one]

theorem norm_one {c : ℂ} (h : star c * c = 1) : ‖c‖ = 1 := by
  rw [Complex.star_def,Complex.conj_mul'] at h
  have eq : ‖c‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg c]

theorem Moves.diagonal_form (a : Moves A 1) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧ A = diagonal d := by
  let d (i) := A i i
  have eq : A = diagonal d := by
    ext i j
    by_cases h : i = j
    · simp [h,d]
    rw [diagonal_apply_ne _ h]
    exact entry_zero a.unitary (a.ray j) h
  refine ⟨d,fun i => norm_one ?_,eq⟩
  have hu := a.unitary
  rw [eq] at hu
  have h := congrArg (fun X : M => X i i) hu
  simpa [mul_diagonal] using h

theorem rotation_constant {k : ℕ} (d : Fin (k+1) → ℂ)
    (move : ∀ i, d (finRotate (k+1) i) = d i) : ∀ i, d i = d 0 := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := move ⟨i,by omega⟩
    rw [finRotate_of_lt (by omega : i < k)] at e
    exact e.trans (ih (by omega))

/-- A positive power fixing all the rays is diagonal. Commutation
with a cyclic shift forces that diagonal to be constant. -/
theorem Moves.cycle (hn : 1 ≤ n) (a : Moves A (finRotate n)) :
    ∃ m : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ A ^ (m+1) = c • (1 : M) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let π := finRotate (k+1)
  let r := orderOf π
  have fixed : Moves (A ^ r) 1 := (pow_orderOf_eq_one π) ▸ a.pow r
  obtain ⟨d,hd,eq⟩ := fixed.diagonal_form
  have invariant : conjN A (diagonal d) = diagonal d := by
    rw [← eq,conjN_apply,← pow_succ',pow_succ,Matrix.mul_assoc,
      mul_eq_one_comm.mp a.unitary,mul_one]
  rw [a.diagonal_action,diagonal_eq_diagonal_iff] at invariant
  have move (i) : d (π i) = d i := by
    simpa [π] using (invariant (π i)).symm
  have positive : 1 ≤ r := orderOf_pos π
  refine ⟨r - 1,d 0,hd 0,?_⟩
  rw [Nat.sub_add_cancel positive,eq]
  ext i j
  by_cases h : i = j
  · simp [h,rotation_constant d move j]
  · simp [Matrix.one_apply,h]

theorem permutation (π : P) : Moves (π⁻¹.permMatrix ℂ) π := by
  refine ⟨by rw [conjTranspose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one],?_⟩
  intro i
  rw [basisP,conjN_ketbra,permMatrix_mulVec,basisP]
  have eq : ((Pi.single i 1 : Fin n → ℂ) ∘ π.symm) = Pi.single (π i) 1 := by
    funext j
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  rw [Equiv.Perm.inv_def,eq]

theorem sum_basis : (∑ i : Fin n, basisP i) = (1 : M) := by
  simp only [basisP_eq,sum_single_one]

/-- Unitary conjugation preserves the sum of a complete family of
orthogonal rays, so all but one image determine the remaining one. -/
theorem complete {A B : M} (a : Aᴴ * A = 1) (b : Bᴴ * B = 1) (k : Fin n)
    (agree : ∀ l, l ≠ k → conjN A (basisP l) = conjN B (basisP l)) :
    ∀ l, conjN A (basisP l) = conjN B (basisP l) := by
  have same : ∑ l, conjN A (basisP l) = ∑ l, conjN B (basisP l) := by
    rw [← map_sum,← map_sum,sum_basis,conjN_apply,conjN_apply,mul_one,mul_one,
      mul_eq_one_comm.mp a,mul_eq_one_comm.mp b]
  have h : ∑ l ∈ Finset.univ.erase k, conjN A (basisP l) =
      ∑ l ∈ Finset.univ.erase k, conjN B (basisP l) :=
    Finset.sum_congr rfl fun l hl => agree l (Finset.mem_erase.mp hl).1
  intro l
  by_cases e : l = k
  · subst l
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add Finset.univ (fun l => conjN B (basisP l)) (Finset.mem_univ k),
      h] at same
    exact add_left_cancel same
  exact agree l e

open QuantumOperations ModelOperations

def Exchanges (O : Operations (Space n)) (W : M) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ A : M, Moves A (Equiv.swap i j) ∧ allows O W A

variable {O : Operations (Space n)} {W : Matrix (Fin n) (Fin n) ℂ}

theorem Exchanges.all (swap : Exchanges O W) (hw : Wᴴ * W = 1) (π : P) :
    ∃ A : M, Moves A π ∧ allows O W A := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,Moves.one,allows.one hw⟩
  | swap_mul _ i j ne ih =>
    obtain ⟨A,a,ha⟩ := swap i j ne
    obtain ⟨B,b,hb⟩ := ih
    exact ⟨A * B,a.mul b,ha.mul hb hw⟩

/-- Inverses of these particular devices follow from finite products.
No topological closure or group action on the larger space is used. -/
theorem Exchanges.inverse (swap : Exchanges O W) (hn : 1 ≤ n) (hw : Wᴴ * W = 1)
    (a : Moves A π) (ha : allows O W A) : allows O W Aᴴ := by
  obtain ⟨B,b,hb⟩ := swap.all hw (finRotate n * π⁻¹)
  have h := b.mul a
  rw [inv_mul_cancel_right] at h
  obtain ⟨m,c,hc,eq⟩ := h.cycle hn
  have back : (B * A) ^ m * B = c • Aᴴ := by
    calc
      _ = ((B * A) ^ (m+1)) * Aᴴ := by
        rw [pow_succ,Matrix.mul_assoc,Matrix.mul_assoc,mul_eq_one_comm.mp a.unitary,mul_one]
      _ = _ := by rw [eq,smul_mul_assoc,one_mul]
  have get := ((hb.mul ha hw).pow hw m).mul hb hw
  rw [back] at get
  unfold allows at get
  have eq' : conjN W (c • Aᴴ) = c • conjN W Aᴴ := by
    rw [conjN_apply,conjN_apply,mul_smul_comm,smul_mul_assoc]
  rwa [eq',turn_phase hc] at get

end
end Theory.RayPermutations
