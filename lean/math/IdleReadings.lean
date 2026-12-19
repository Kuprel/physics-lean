import math.IdlePlacement

/-!
# The matrix of an extended preparation

When the two guest sites use the same axes, exchanging the last two
tensor factors in a reading simply exchanges their indices. Only the
linear tensor coordinates are used, with no positivity assumption.
-/
namespace Theory.IdlePlacement
noncomputable section
open StateCount ManyTables ManyBitPauli QuantumTheory ModelOperations
open scoped TensorProduct

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F)
local notation "V" => StateCount.System.Space (F 2)

def order (n : ℕ) : Position → Equiv.Perm (Fin (n+2))
  | .last => Equiv.refl _
  | .previous => Equiv.swap (Fin.last n).castSucc (Fin.last (n+1))

theorem order_early (n : ℕ) (k : Fin (n+1)) :
    order (n+1) .previous k.castSucc.castSucc = k.castSucc.castSucc := by
  exact Equiv.swap_apply_of_ne_of_ne
    (by simp) (by simp)

theorem order_mid (n : ℕ) :
    order n .previous (Fin.last n).castSucc = Fin.last (n+1) :=
  Equiv.swap_apply_left _ _

theorem order_end (n : ℕ) :
    order n .previous (Fin.last (n+1)) = (Fin.last n).castSucc :=
  Equiv.swap_apply_right _ _

theorem order_zero {n : ℕ} (hn : 1 ≤ n) (p : Position) : order n p 0 = 0 := by
  cases p with
  | last => rfl
  | previous =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact order_early k 0

theorem entry (n : ℕ) (x : (F (size n)).Space) (y : V) (i j : Bits (n+2)) :
    matrix T b (n+1) ((split T n).symm (x ⊗ₜ[ℝ] y)) i j =
      matrix T b n x (Fin.init i) (Fin.init j) *
        (b (n+1) y).val (i (Fin.last _)) (j (Fin.last _)) :=
  split_entry T b ((split T n).apply_symm_apply _) i j

theorem previous_product (n : ℕ) (x : (F (size n)).Space) (y z : V) :
    (read T (n+1) .previous).symm ((split T n).symm (x ⊗ₜ[ℝ] y) ⊗ₜ[ℝ] z) =
      (split T (n+1)).symm ((split T n).symm (x ⊗ₜ[ℝ] z) ⊗ₜ[ℝ] y) := by
  apply (read T (n+1) .previous).injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [read,previous,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.rightComm_tmul,
    TensorProduct.congr_symm,LinearEquiv.refl_symm]

theorem previous_entry (n : ℕ) (axes : b (n+2) = b (n+1))
    (x : (F (size (n+1))).Space) (y : V) (i j : Bits (n+3)) :
    let e := order (n+1) .previous
    matrix T b (n+2) ((read T (n+1) .previous).symm (x ⊗ₜ[ℝ] y)) i j =
      matrix T b (n+1) x (Fin.init (i ∘ e)) (Fin.init (j ∘ e)) *
        (b (n+2) y).val (i (e (Fin.last _))) (j (e (Fin.last _))) := by
  dsimp only
  obtain ⟨q,rfl⟩ := (split T n).symm.surjective x
  induction q with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add,TensorProduct.add_tmul,Matrix.add_apply,hu,hv,add_mul]
  | tmul u v =>
    have early (a : Bits (n+3)) :
        Fin.init (Fin.init (a ∘ order (n+1) .previous)) = Fin.init (Fin.init a) := by
      funext k
      exact congrArg a (order_early n k)
    rw [previous_product,entry,entry,entry,early,early]
    simp only [Fin.init,Function.comp_apply,order_end,order_mid,axes]
    rw [mul_right_comm]

/-- Only positive-numbered sites need to agree. Site zero is free
to use its own coordinate convention. -/
def Coherent : Prop := ∀ n, b (n+2) = b (n+1)

theorem Coherent.succ {b : Sites F} (axes : Coherent b) {n : ℕ} (hn : 1 ≤ n) :
    b (n+1) = b n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact axes k

theorem read_entry {n : ℕ} (hn : 1 ≤ n) (p : Position)
    (axes : p = .previous → b (n+1) = b n)
    (x : (F (size n)).Space) (y : V) (i j : Bits (n+2)) :
    let e := order n p
    matrix T b (n+1) ((read T n p).symm (x ⊗ₜ[ℝ] y)) i j =
      matrix T b n x (Fin.init (i ∘ e)) (Fin.init (j ∘ e)) *
        (b (n+1) y).val (i (e (Fin.last _))) (j (e (Fin.last _))) := by
  cases p with
  | last => exact entry T b n x y i j
  | previous =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact previous_entry T b k (axes rfl) x y i j

end
end Theory.IdlePlacement
