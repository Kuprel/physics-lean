import math.ManyBitPauli

/-!
# Gates on specified wires of a finite register

Bits are functions on the wire index set. A single-qubit matrix is
tensored with identities on all other wires. The controlled flip is
the permutation adding the control bit to the target bit modulo two.
-/
namespace Theory.RegisterCircuit
open Matrix ManyBitPauli Universal Qubit
noncomputable section

variable {m : ℕ} {i j : Fin m}

def place (i : Fin m) (U : BitMat) : Register m :=
  piKron fun k => if k = i then U else 1

theorem place_apply (i : Fin m) (U : BitMat) (x y : Bits m) :
    place i U x y = U (x i) (y i) * ∏ k ∈ Finset.univ.erase i,
      (1 : BitMat) (x k) (y k) := by
  rw [place,piKron_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ite_eq_left rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [ite_eq_right (Finset.mem_erase.mp hk).1]

theorem place_one (i : Fin m) : place i 1 = 1 := by
  simp only [place,ite_self,piKron_one]

theorem place_add (i : Fin m) (U V : BitMat) :
    place i (U+V) = place i U + place i V := by
  ext x y
  simp only [Matrix.add_apply,place_apply,add_mul]

theorem place_smul (i : Fin m) (c : ℂ) (U : BitMat) :
    place i (c • U) = c • place i U := by
  ext x y
  simp only [Matrix.smul_apply,place_apply,smul_eq_mul,mul_assoc]

theorem place_mul (i : Fin m) (U V : BitMat) :
    place i U * place i V = place i (U * V) := by
  unfold place
  rw [piKron_mul]
  congr 1
  funext k
  split <;> simp

theorem place_star (i : Fin m) (U : BitMat) : (place i U)ᴴ = place i Uᴴ := by
  unfold place
  rw [piKron_star]
  congr 1
  funext k
  split <;> simp

theorem place_comm (h : i ≠ j) (U V : BitMat) : place i U * place j V = place j V * place i U := by
  unfold place
  rw [piKron_mul,piKron_mul]
  congr 1
  funext k
  by_cases e : k = i
  · subst k
    simp [h]
  simp [e]

def letter (i : Fin m) (a : Fin 4) : Labels m := fun k => if k = i then a else 0

def pair (i j : Fin m) (a b : Fin 4) : Labels m :=
  fun k => if k = i then a else if k = j then b else 0

theorem string_letter (i : Fin m) (a : Fin 4) :
    pauliString (letter i a) = place i (pauli4 a) := by
  unfold pauliString letter place
  congr 1
  funext k
  split <;> rfl

theorem string_pair (h : i ≠ j) (a b : Fin 4) :
    pauliString (pair i j a b) = place i (pauli4 a) * place j (pauli4 b) := by
  unfold pauliString pair place
  rw [piKron_mul]
  congr 1
  funext k
  by_cases e : k = i
  · subst k
    simp [h]
  by_cases f : k = j <;> simp [e,f,Ne.symm h,pauli4_zero]

def toggle (i j : Fin m) (x : Bits m) : Bits m :=
  fun k => if k = j then x j + x i else x k

theorem toggle_twice (h : i ≠ j) (x : Bits m) : toggle i j (toggle i j x) = x := by
  funext k
  by_cases e : k = j
  · subst k
    simp only [toggle,ite_true,ite_eq_right h,add_assoc]
    have d : x i + x i = 0 := by generalize x i = a; fin_cases a <;> decide
    rw [d,add_zero]
  simp [toggle,e]

def cnot (i j : Fin m) : Register m := Matrix.of fun x y => if toggle i j x = y then 1 else 0

theorem cnot_mul (i j : Fin m) (U : Register m) (x y : Bits m) :
    (cnot i j * U) x y = U (toggle i j x) y := by
  simp [cnot,Matrix.mul_apply]

theorem cnot_star (h : i ≠ j) : (cnot i j)ᴴ = cnot i j := by
  ext x y
  have e : toggle i j y = x ↔ toggle i j x = y :=
    ⟨fun hx => hx ▸ toggle_twice h y,fun hy => hy ▸ toggle_twice h x⟩
  simp [cnot,conjTranspose_apply,e]

theorem cnot_square (h : i ≠ j) : cnot i j * cnot i j = 1 := by
  ext x y
  rw [cnot_mul]
  simp [cnot,toggle_twice h,Matrix.one_apply]

theorem place_z (i : Fin m) :
    place i σz = diagonal fun x => σz (x i) (x i) := by
  ext x y
  by_cases e : x = y
  · subst y
    simp [place_apply]
  rw [diagonal_apply_ne _ e,place_apply]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp e
  by_cases h : k = i
  · subst k
    have a : σz (x i) (y i) = 0 := by
      generalize x i = a at *
      generalize y i = b at *
      fin_cases a <;> fin_cases b <;> simp_all [σz]
    rw [a,zero_mul]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    (by rw [Matrix.one_apply,ite_eq_right hk]),mul_zero]

/-- Conjugation pulls a Z on the target back to the two-site parity. -/
theorem cnot_z (h : i ≠ j) :
    cnot i j * place j σz * cnot i j = place i σz * place j σz := by
  have step (a b : Fin 2) : σz (b+a) (b+a) = σz a a * σz b b := by
    fin_cases a <;> fin_cases b <;> simp [σz]
  rw [place_z,place_z,Matrix.mul_assoc]
  ext x y
  rw [cnot_mul,diagonal_mul,diagonal_mul]
  by_cases e : x = y
  · subst y
    simp [cnot,toggle_twice h,toggle,step]
  simp [cnot,toggle_twice h,e,diagonal_apply_ne]

end
end Theory.RegisterCircuit
