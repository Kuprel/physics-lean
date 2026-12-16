import FromAxioms.ChoiRank

/-!
# Finite Stinespring dilation

Put the environment first. Its minimum dimension is the Choi rank.
At fixed environment dimension any two dilations differ by a unitary
on that register alone. The implementation with two pure auxiliary
registers also covers unequal input and output dimensions.
-/

namespace FromAxioms.Stinespring
noncomputable section
open Matrix QuantumCode QuantumChannels Choi Composite
open scoped ComplexOrder Kronecker
variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ι] [DecidableEq ι] {Φ : Choi.Map n m}

structure Dilates (Φ : Choi.Map n m) (V : Matrix (ι × m) n ℂ) : Prop where
  isometry : Vᴴ * V = 1
  discard : ∀ ρ, ptraceA (V * ρ * Vᴴ) = Φ ρ

def stack (K : ι → Matrix m n ℂ) : Matrix (ι × m) n ℂ :=
  Matrix.of fun i x => K i.1 i.2 x

omit [DecidableEq ι] [DecidableEq m] [DecidableEq n] [Fintype m] in
theorem reduce (V : Matrix (ι × m) n ℂ) (ρ : Matrix n n ℂ) :
    ptraceA (V * ρ * Vᴴ) = operation (block V) ρ := by
  change _ = evolve _ _
  ext a b
  rw [ptraceA_apply,evolve,Matrix.sum_apply]
  rfl

omit [DecidableEq ι] [DecidableEq m] in
theorem dilation (h : IsChannel Φ) {K : ι → Matrix m n ℂ}
    (hk : Φ = operation K) : Dilates Φ (stack K) := by
  let V := stack K
  have he (ρ : Matrix n n ℂ) : ptraceA (V * ρ * Vᴴ) = Φ ρ := by
    rw [reduce,hk]
    rfl
  refine ⟨?_,he⟩
  have ht (ρ : Matrix n n ℂ) : (Vᴴ * V * ρ).trace = ((1 : Matrix n n ℂ) * ρ).trace := by
    rw [← trace_mul_cycle V ρ Vᴴ,← ptraceA_trace,he,h.tp,Matrix.one_mul]
  ext a b
  have hu := ht (single b a 1)
  rw [trace_mul_single,trace_mul_single] at hu
  simpa using hu

omit [DecidableEq ι] [DecidableEq m] in
theorem represented {V : Matrix (ι × m) n ℂ} (h : Dilates Φ V) :
    Φ = operation (block V) :=
  LinearMap.ext fun ρ => (h.discard ρ).symm.trans (reduce V ρ)

theorem minimal (h : IsChannel Φ) :
    ∃ V : Matrix (Fin (matrix Φ).rank × m) n ℂ, Dilates Φ V := by
  obtain ⟨K,hk⟩ := optimal (choi.mp h.cp)
  exact ⟨stack K,dilation h hk⟩

omit [DecidableEq ι] [DecidableEq m] in
theorem dimension {V : Matrix (ι × m) n ℂ} (hv : Dilates Φ V) :
    (matrix Φ).rank ≤ Fintype.card ι :=
  lower _ (represented hv)

/-- In particular this gives uniqueness at the minimum dimension. -/
theorem unique {V W : Matrix (ι × m) n ℂ} (hv : Dilates Φ V) (hw : Dilates Φ W) :
    ∃ U : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ ∧ U ⊗ₖ (1 : Matrix m m ℂ) * V = W := by
  have he : columns (block V) * (columns (block V))ᴴ =
      columns (block W) * (columns (block W))ᴴ := by
    rw [← factor,← factor,← represented hv,← represented hw]
  have hg := congrArg Matrix.transpose he
  simp only [transpose_mul,conjTranspose_transpose,← transpose_conjTranspose] at hg
  obtain ⟨U,hu,heq⟩ := gram hg
  refine ⟨U,mem_unitaryGroup_iff'.mpr hu,?_⟩
  ext ⟨i,a⟩ b
  have ht := congrArg (fun M : Matrix ι (n × m) ℂ => M i (b,a)) heq
  simp [Matrix.mul_apply,Fintype.sum_prod_type,one_apply]
  exact ht

omit [Fintype m] in
/-- Appending a basis state amounts to tensoring with its pure density matrix. -/
theorem pure (q : m) (ρ : Matrix n n ℂ) :
    append (n := n) q * ρ * (append (n := n) q)ᴴ = ρ ⊗ₖ single q q (1:ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hb : b = q <;> by_cases hd : d = q <;>
    simp [Matrix.mul_apply,append,single_apply,hb,hd,ite_and,eq_comm,apply_ite] <;> grind

/-- A pure auxiliary input is enough even if the input and output
dimensions differ. Use two copies of the output register initialized
at q. Return the last register after joint unitary evolution. -/
theorem unitary_realization (h : IsChannel Φ) (q : m) :
    ∃ U : Matrix ((n × m) × m) ((n × m) × m) ℂ, U ∈ unitaryGroup _ ℂ ∧
      ∀ ρ, Φ ρ = ptraceA (U * ((ρ ⊗ₖ single q q (1:ℂ)) ⊗ₖ single q q (1:ℂ)) * Uᴴ) := by
  obtain ⟨K,_,he⟩ := h.kraus
  have hd := dilation h (K := K) (LinearMap.ext he)
  let J : Matrix ((n × m) × m) n ℂ := append (n := n × m) q * append (n := n) q
  have hj : Jᴴ * J = 1 := by
    unfold J
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (append (n := n × m) q)ᴴ,append_isometry,
      Matrix.one_mul,append_isometry]
  obtain ⟨U,hu,heq⟩ := gram (hj.trans hd.isometry.symm)
  refine ⟨U,mem_unitaryGroup_iff'.mpr hu,fun ρ => ?_⟩
  rw [← hd.discard,← heq,← pure,← pure]
  simp only [J,conjTranspose_mul,Matrix.mul_assoc]

end
end FromAxioms.Stinespring
