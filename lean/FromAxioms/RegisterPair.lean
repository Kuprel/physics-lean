import FromAxioms.ManyQubitGroup
import FromAxioms.UnitaryActions

/-!
# A pair of sites and its spectators

The same permutation of tensor factors handles arbitrary pairs, adjacent
or otherwise. In these coordinates a gate is V tensored with the identity.
-/
namespace FromAxioms.RegisterPair
open Matrix Universal TwoQubitGroup ManyBitPauli ManyQubitGroup UnitaryActions
open scoped Kronecker
open Complex (I)
noncomputable section

abbrev Two := Fin 2 × Fin 2
abbrev PairMat := Matrix Two Two ℂ
variable {m : ℕ} {i j : Fin m}

abbrev Rest (i j : Fin m) := {k : Fin m // k ≠ i ∧ k ≠ j} → Fin 2

def separate (h : i ≠ j) : Bits m ≃ Two × Rest i j where
  toFun x := ((x i, x j), fun k => x k)
  invFun y k := if hi : k = i then y.1.1 else if hj : k = j then y.1.2 else y.2 ⟨k,hi,hj⟩
  left_inv x := by funext k; dsimp; split_ifs <;> simp_all
  right_inv := by
    rintro ⟨⟨a,b⟩,x⟩
    simp [h.symm, fun k : {k : Fin m // k ≠ i ∧ k ≠ j} => k.property.1,
      fun k : {k : Fin m // k ≠ i ∧ k ≠ j} => k.property.2]

def onPair (h : i ≠ j) (V : PairMat) : Register m :=
  (V ⊗ₖ (1 : Matrix (Rest i j) (Rest i j) ℂ)).submatrix (separate h) (separate h)

theorem onPair_unitary (h : i ≠ j) {V : PairMat} (hv : Vᴴ * V = 1) :
    (onPair h V)ᴴ * onPair h V = 1 := by
  rw [onPair, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, hv, conjTranspose_one, mul_one, one_kronecker_one, submatrix_one_equiv]

theorem onPair_pauli (h : i ≠ j) {s : Labels m} (hs : sites s ⊆ {i,j}) :
    onPair h (pauli4 (s i) ⊗ₖ pauli4 (s j)) = pauliString s := by
  ext x y
  let f := fun k => pauli4 (s k) (x k) (y k)
  let r : Bits m → Rest i j := fun z k => z k
  have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  change f i * f j * (1 : Matrix (Rest i j) (Rest i j) ℂ) (r x) (r y) = ∏ k, f k
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f hm, ← mul_assoc, one_apply]
  congr 1
  have h0 (k : Fin m) (hi : k ≠ i) (hj : k ≠ j) : s k = 0 := by
    by_contra hn
    have := hs (site_iff.mpr hn)
    simp [hi,hj] at this
  split_ifs with he
  · symm
    apply Finset.prod_eq_one
    intro k hk
    simp only [Finset.mem_erase] at hk
    have ek : x k = y k := congrFun he ⟨k,hk.2.1,hk.1⟩
    simp [f, pauli4_zero, h0 k hk.2.1 hk.1, ek]
  · obtain ⟨⟨k,hi,hj⟩,hk⟩ := Function.ne_iff.mp he
    change x k ≠ y k at hk
    symm
    apply Finset.prod_eq_zero (i := k) (by simp [hi,hj])
    simp [f, pauli4_zero, h0 k hi hj, one_apply, hk]

theorem onPair_rotation (h : i ≠ j) {s : Labels m} (hs : sites s ⊆ {i,j}) (t : ℝ) :
    ∃ V : PairMat, Vᴴ * V = 1 ∧
      onPair h V = NormedSpace.exp ((t : ℂ) • (I • pauliString s)) := by
  let A := pauli4 (s i) ⊗ₖ pauli4 (s j)
  have ha : A.IsHermitian := by simp [A,IsHermitian,conjTranspose_kronecker,pauli4_conjTranspose]
  have hh (a : Fin 4) : pauli4 a * pauli4 a = 1 := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b,rfl⟩
    · rw [pauli4_zero, one_mul]
    · rw [pauli4_succ, pauli_mul_self]
  have hsq : A * A = 1 := by unfold A; rw [ ← mul_kronecker_mul, hh, hh, one_kronecker_one]
  refine ⟨_,exp_unitary ha t,?_⟩
  rw [exp_involution ha hsq, exp_involution (string_hermitian s) (string_square s),
    ← onPair_pauli h hs]
  simp only [A,onPair,add_kronecker,smul_kronecker,one_kronecker_one,
    submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,submatrix_one_equiv]

theorem pairSteps_of_local (hm : 2 ≤ m) {H : Submonoid (Register m)}
    (hl : ∀ i j : Fin m, ∀ h : i ≠ j, ∀ V : PairMat, Vᴴ * V = 1 → onPair h V ∈ H) :
    PairSteps H := by
  intro s _ hs t
  obtain ⟨s',hs',_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hs
    (by simpa using hm)
  obtain ⟨i,j,h,rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨V,hv,he⟩ := onPair_rotation h hs' t
  rw [← he]
  exact hl i j h V hv

end
end FromAxioms.RegisterPair
