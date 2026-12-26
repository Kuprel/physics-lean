import math.Stinespring

/-!
# Causal normalization and sequential finite memory

History indices are ordered (new output, (past, new input)). We store
conjugated path amplitudes, so their Gram matrix is the unnormalized Choi
matrix. Each local isometry emits an output and passes only memory to the
next step. The memory dimension can vary at every cut.
-/
namespace Theory.CausalCircuit
open Matrix Composite QuantumCode
open scoped Kronecker ComplexOrder
noncomputable section

variable {H I O M N : Type}

def flatten (Q : Matrix (O × M) H ℂ) : Matrix M (O × H) ℂ :=
  of fun m x => Q (x.1,m) x.2

def expand (D : Matrix M (O × H) ℂ) : Matrix (O × M) H ℂ :=
  of fun x h => D x.2 (x.1,h)

theorem cut [Fintype M] [Fintype O] (Q : Matrix (O × M) H ℂ) :
    ptraceA ((flatten Q)ᴴ * flatten Q) = Qᴴ * Q := by
  ext i j
  simp [ptraceA_apply, Matrix.mul_apply, Fintype.sum_prod_type, flatten]

def inc [DecidableEq N] (f : M → N) : Matrix N M ℂ :=
  of fun n m => if n = f m then 1 else 0

theorem inc_iso [Fintype N] [DecidableEq N] [DecidableEq M]
    {f : M → N} (hf : Function.Injective f) : (inc f)ᴴ * inc f = 1 := by
  ext i j
  simp [inc, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, eq_comm]

theorem lift_iso [Fintype M] [Fintype I] [DecidableEq I]
    (P : Matrix M H ℂ) :
    (P ⊗ₖ (1 : Matrix I I ℂ))ᴴ * (P ⊗ₖ (1 : Matrix I I ℂ)) = (Pᴴ * P) ⊗ₖ (1 : Matrix I I ℂ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]

theorem iso_gram [Fintype N] [Fintype M] [DecidableEq M]
    {U : Matrix N M ℂ} (hu : Uᴴ * U = 1) (P : Matrix M H ℂ) :
    (U * P)ᴴ * (U * P) = Pᴴ * P := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]

theorem flat_pad [Fintype M] [Fintype O] [DecidableEq O]
    (K : Matrix N M ℂ) (Q : Matrix (O × M) H ℂ) :
    flatten (((1 : Matrix O O ℂ) ⊗ₖ K) * Q) = K * flatten Q := by
  ext i j
  simp [flatten,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

/-- The causal trace rule, beginning with the empty history. -/
inductive Normal : {H : Type} → [Fintype H] → [DecidableEq H] → Matrix H H ℂ → Prop
  | empty : Normal (1 : Matrix Unit Unit ℂ)
  | step {H I O : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      [Fintype O] [DecidableEq O] [Nonempty O] {X : Matrix H H ℂ}
      {Y : Matrix (O × (H × I)) (O × (H × I)) ℂ}
      (prev : Normal X) (pos : Y.PosSemidef)
      (causal : ptraceA Y = X ⊗ₖ (1 : Matrix I I ℂ)) : Normal Y

/-- Independent operational definition. There is no Choi constraint here. -/
inductive Run : {H M : Type} → [Fintype H] → [DecidableEq H] → [Fintype M] →
    [DecidableEq M] → Matrix M H ℂ → Prop
  | empty : Run (1 : Matrix Unit Unit ℂ)
  | step {H I O M N : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      [Fintype O] [DecidableEq O] [Nonempty O] [Fintype M] [DecidableEq M]
      [Fintype N] [DecidableEq N] {P : Matrix M H ℂ}
      (prev : Run P) (W : Matrix (O × N) (M × I) ℂ) (iso : Wᴴ * W = 1) :
      Run (flatten (W * (P ⊗ₖ (1 : Matrix I I ℂ))))

theorem necessary [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]
    {P : Matrix M H ℂ} (h : Run P) : Normal (Pᴴ * P) := by
  induction h with
  | empty => simpa using Normal.empty
  | step _ W iso ih =>
    exact .step ih (posSemidef_conjTranspose_mul_self _)
      (by rw [cut, iso_gram iso, lift_iso])

def Realized [Fintype H] [DecidableEq H] (X : Matrix H H ℂ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (P : Matrix M H ℂ),
    Run P ∧ Pᴴ * P = X

/-- An arbitrary Gram factor of the next history can be reached by a local
isometry. Padding gives room for unused input directions as well. -/
theorem extend [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype M] [DecidableEq M]
    {P : Matrix M H ℂ} (prev : Run P)
    {Y : Matrix (O × (H × I)) (O × (H × I)) ℂ} (pos : Y.PosSemidef)
    (causal : ptraceA Y = (Pᴴ * P) ⊗ₖ (1 : Matrix I I ℂ)) : Realized Y := by
  obtain ⟨D,hd⟩ := Choi.thin pos
  let Q := expand Dᴴ
  have hq : (flatten Q)ᴴ * flatten Q = Y := by
    change (Dᴴ)ᴴ * Dᴴ = Y
    rw [conjTranspose_conjTranspose]
    exact hd.symm
  let L := P ⊗ₖ (1 : Matrix I I ℂ)
  have eq : Lᴴ * L = Qᴴ * Q := by
    unfold L
    rw [← cut Q, hq, causal, lift_iso]
  let S := (M × I) ⊕ Fin Y.rank
  obtain ⟨o⟩ := ‹Nonempty O›
  let J : Matrix (O × S) (M × I) ℂ := inc (fun m => (o,Sum.inl m))
  let K : Matrix S (Fin Y.rank) ℂ := inc Sum.inr
  have hj : Jᴴ * J = 1 := inc_iso (by intro x y e; exact Sum.inl_injective (congrArg Prod.snd e))
  have hk : Kᴴ * K = 1 := inc_iso Sum.inr_injective
  let F := (1 : Matrix O O ℂ) ⊗ₖ K
  have hf : Fᴴ * F = 1 := by
    unfold F
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one,
      Matrix.one_mul,hk,one_kronecker_one]
  have he : (J * L)ᴴ * (J * L) = (F * Q)ᴴ * (F * Q) := by
    rw [iso_gram hj, iso_gram hf,eq]
  obtain ⟨U,hu,e⟩ := QuantumCode.gram he
  have hw : (U * J)ᴴ * (U * J) = 1 := (iso_gram hu _).trans hj
  refine ⟨S,inferInstance,inferInstance,_,Run.step prev (U * J) hw,?_⟩
  change (flatten (U * J * L))ᴴ * flatten (U * J * L) = _
  rw [Matrix.mul_assoc, e]
  unfold F
  rw [flat_pad, iso_gram hk, hq]

theorem iff_memory [Fintype H] [DecidableEq H] (X : Matrix H H ℂ) :
    Normal X ↔ Realized X := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨Unit,inferInstance,inferInstance,1,.empty,by simp⟩
    | step _ pos causal ih =>
      obtain ⟨M,_,_,P,hp,rfl⟩ := ih
      exact extend hp pos causal
  · rintro ⟨M,_,_,P,hp,rfl⟩
    exact necessary hp

end
end Theory.CausalCircuit
