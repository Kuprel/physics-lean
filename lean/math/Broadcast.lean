import math.StateExtension

/-!
# Necessity of commutation for exact broadcasting

For two input states A and B, put T = A+B and solve LT+TL = A.
A channel reproducing both states in each output preserves the
quadratic error of estimating L on either output. The equality case
identifies the two actions on the joint state. Tracing out one output
then forces L to commute with T.
-/

namespace Theory.Broadcast
noncomputable section
open Matrix Choi QuantumChannels QuantumCode Composite
open scoped ComplexOrder Kronecker
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {A B T L : Matrix n n ℂ}

theorem diagonal_solution (ha : A.PosSemidef) (hb : B.PosSemidef) (d : n → ℝ)
    (he : A+B = diagonal (fun i => (d i : ℂ))) :
    ∃ X : Matrix n n ℂ, X.IsHermitian ∧ X * (A+B) + (A+B) * X = A := by
  let X := Matrix.of fun i j => A i j / ((d i : ℂ) + d j)
  have hd (i : n) : A i i + B i i = (d i : ℂ) := by
    simpa using congrArg (fun M => M i i) he
  have hn (i : n) : 0 ≤ (d i:ℂ) := by
    rw [← hd]
    exact add_nonneg ha.diag_nonneg hb.diag_nonneg
  refine ⟨X,?_,?_⟩
  · ext i j
    change star (A j i / ((d j:ℂ)+d i)) = _
    rw [star_div₀,star_add,show star (A j i) = A i j from congrArg
      (fun M => M i j) ha.isHermitian.eq]
    simp [X,add_comm]
  · rw [he]
    ext i j
    rw [Matrix.add_apply,mul_diagonal,diagonal_mul,mul_comm (d i:ℂ),← mul_add,add_comm (d j:ℂ)]
    by_cases h : (d i:ℂ)+d j = 0
    · have hj : A j j = 0 := by
        apply le_antisymm _ ha.diag_nonneg
        calc
          A j j ≤ A j j + B j j := le_add_of_nonneg_right hb.diag_nonneg
          _ = (d j:ℂ) := hd j
          _ ≤ (d i:ℂ) + d j := le_add_of_nonneg_left (hn i)
          _ = 0 := h
      have hz := (ha.dotProduct_mulVec_zero_iff (x := (Pi.single j 1))).mp (by
        simp [Pi.single_apply,dotProduct,hj])
      rw [mulVec_single_one] at hz
      rw [h,mul_zero]
      exact (congrFun hz i).symm
    · exact div_mul_cancel₀ _ h

theorem solve (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ L : Matrix n n ℂ, L.IsHermitian ∧ L * (A+B) + (A+B) * L = A := by
  let h := (ha.add hb).isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hv : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have he : Uᴴ*A*U + Uᴴ*B*U = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    rw [← Matrix.add_mul,← Matrix.mul_add]
    have hd : A+B = U * diagonal (fun i => (h.eigenvalues i:ℂ)) * Uᴴ := h.spectral_theorem
    conv_lhs => rw [hd]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  obtain ⟨X,hx,hsol⟩ := diagonal_solution (ha.conjTranspose_mul_mul_same U)
    (hb.conjTranspose_mul_mul_same U) _ he
  refine ⟨U*X*Uᴴ,?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,
      Matrix.mul_assoc]
  · rw [← Matrix.add_mul,← Matrix.mul_add] at hsol
    have ht := congrArg (fun M => U * M * Uᴴ) hsol
    rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc U (Uᴴ*A),← Matrix.mul_assoc U Uᴴ,
      hu,Matrix.one_mul,Matrix.mul_assoc A,hu,Matrix.mul_one] at ht
    rw [← Matrix.mul_assoc U X,← Matrix.mul_assoc (U*X) _ U,
      Matrix.mul_assoc _ U Uᴴ,hu,Matrix.mul_one,← Matrix.mul_assoc _ _ X,
      ← Matrix.mul_assoc U _ U,← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul] at ht
    simpa only [Matrix.mul_assoc] using ht


end
end Theory.Broadcast

/-! ## Equality in the quadratic error bound -/

namespace Theory.Broadcast
noncomputable section
open Matrix Choi QuantumChannels QuantumCode Composite
open scoped ComplexOrder Kronecker
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {A B T L : Matrix n n ℂ}
variable {m : Type v} [Fintype m] [DecidableEq m] {Y : Matrix m m ℂ}
  {Φ : Choi.Map n m}

/-- If the two moments are preserved, reading Y on the output has zero
mean square error for L on the support of T. -/
theorem equality (hc : IsChannel Φ) (ht : T.PosSemidef)
    (hl : L.IsHermitian) (hy : Y.IsHermitian)
    (h₁ : (Y * Φ (L*T+T*L)).trace = (L * (L*T+T*L)).trace)
    (h₂ : (Y * Y * Φ T).trace = (L * L * T).trace) :
    Y * Φ T = Φ (L*T) ∧ Φ T * Y = Φ (T*L) := by
  obtain ⟨K,_,hk⟩ := hc.kraus
  let Z := fun i => Y * K i - K i * L
  have he : ∑ i, Z i * T * (Z i)ᴴ =
      Y * Φ T * Y - Y * Φ (T*L) - Φ (L*T) * Y + Φ (L*T*L) := by
    simp only [hk,evolve,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Z,conjTranspose_sub,conjTranspose_mul,hy.eq,hl.eq,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have hz : (∑ i, Z i * T * (Z i)ᴴ).trace = 0 := by
    rw [he,trace_add,trace_sub,trace_sub,trace_mul_cycle Y _ Y,h₂,hc.tp,
      trace_mul_comm (Φ (L*T)) Y,trace_mul_cycle L T L]
    rw [map_add,Matrix.mul_add,trace_add,Matrix.mul_add,trace_add,← Matrix.mul_assoc L L T,
      ← Matrix.mul_assoc L T L,trace_mul_cycle L T L] at h₁
    linear_combination -h₁
  have hver (i) : Z i * T = 0 := by
    rw [trace_sum] at hz
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => (ht.mul_mul_conjTranspose_same (Z j)).trace_nonneg)).mp hz i (Finset.mem_univ i)
    have hp := (ht.mul_mul_conjTranspose_same (Z i)).trace_eq_zero_iff.mp h0
    obtain ⟨D,hd⟩ := Choi.thin ht
    rw [hd,← Matrix.mul_assoc,Matrix.mul_assoc (Z i * D),← conjTranspose_mul] at hp
    rw [hd,← Matrix.mul_assoc,self_mul_conjTranspose_eq_zero.mp hp,Matrix.zero_mul]
  have heq (i) : Y * (K i * T) = K i * (L * T) := by
    have h := hver i
    rwa [show Z i = Y * K i - K i * L from rfl,Matrix.sub_mul,sub_eq_zero,
      Matrix.mul_assoc,Matrix.mul_assoc] at h
  constructor
  · rw [hk,hk,evolve,evolve,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc,heq]
  · rw [hk,hk,evolve,evolve,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg Matrix.conjTranspose (heq i)
    simp only [conjTranspose_mul,hy.eq,hl.eq,ht.isHermitian.eq] at h
    simpa only [Matrix.mul_assoc] using congrArg (K i * ·) h


def left (L : Matrix n n ℂ) := L ⊗ₖ (1 : Matrix n n ℂ)
def right (L : Matrix n n ℂ) := (1 : Matrix n n ℂ) ⊗ₖ L

theorem left_mul (L : Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) :
    ptraceB (left L * M) = L * ptraceB M := by
  ext i j
  simp only [ptraceB_apply,Matrix.mul_apply,Fintype.sum_prod_type,left,
    kronecker_apply,Matrix.one_apply,Finset.mul_sum]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

theorem mul_left (L : Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) :
    ptraceB (M * left L) = ptraceB M * L := by
  ext i j
  simp only [ptraceB_apply,Matrix.mul_apply,Fintype.sum_prod_type,left,
    kronecker_apply,Matrix.one_apply,Finset.sum_mul]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

theorem right_mul (L : Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) :
    ptraceA (right L * M) = L * ptraceA M := by
  ext i j
  simp only [ptraceA_apply,Matrix.mul_apply,Fintype.sum_prod_type,right,
    kronecker_apply,Matrix.one_apply,Finset.mul_sum]
  simp only [ite_mul,one_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

theorem cycle_right (L : Matrix n n ℂ) (M : Matrix (n × n) (n × n) ℂ) :
    ptraceB (right L * M) = ptraceB (M * right L) := by
  ext i j
  simp only [ptraceB_apply,Matrix.mul_apply,Fintype.sum_prod_type,right,
    kronecker_apply,Matrix.one_apply]
  simp only [ite_mul,mul_ite,one_mul,zero_mul,mul_zero,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [mul_comm]


def Copies (Φ : Choi.Map n (n × n)) (A : Matrix n n ℂ) :=
  ptraceB (Φ A) = A ∧ ptraceA (Φ A) = A

variable {Ψ : Choi.Map n (n × n)}

omit [DecidableEq n] in
theorem Copies.add (h : Copies Ψ A) (k : Copies Ψ B) : Copies Ψ (A+B) := by
  unfold Copies
  rw [map_add]
  constructor
  · have hx : ptraceB (Ψ A + Ψ B) = ptraceB (Ψ A) + ptraceB (Ψ B) := by
      ext
      simp only [ptraceB_apply,Matrix.add_apply,Finset.sum_add_distrib]
    rw [hx,h.1,k.1]
  · have hx : ptraceA (Ψ A + Ψ B) = ptraceA (Ψ A) + ptraceA (Ψ B) := by
      ext
      simp only [ptraceA_apply,Matrix.add_apply,Finset.sum_add_distrib]
    rw [hx,h.2,k.2]

theorem central (hc : IsChannel Ψ) (ht : T.PosSemidef) (hl : L.IsHermitian)
    (h : Copies Ψ T) (k : Copies Ψ (L*T+T*L)) : L * T = T * L := by
  have el : (left L).IsHermitian := by
    rw [IsHermitian,left,conjTranspose_kronecker,hl.eq,conjTranspose_one]
  have er : (right L).IsHermitian := by
    rw [IsHermitian,right,conjTranspose_kronecker,hl.eq,conjTranspose_one]
  have a := equality hc ht hl el (by rw [← ptraceB_trace,left_mul,k.1])
    (by rw [← ptraceB_trace,Matrix.mul_assoc,left_mul,left_mul,h.1,Matrix.mul_assoc])
  have b := equality hc ht hl er (by rw [← ptraceA_trace,right_mul,k.2])
    (by rw [← ptraceA_trace,Matrix.mul_assoc,right_mul,right_mul,h.2,Matrix.mul_assoc])
  calc
    L * T = ptraceB (left L * Ψ T) := by rw [left_mul,h.1]
    _ = ptraceB (right L * Ψ T) := by rw [a.1,b.1]
    _ = ptraceB (Ψ T * right L) := cycle_right _ _
    _ = ptraceB (Ψ T * left L) := by rw [a.2,b.2]
    _ = T * L := by rw [mul_left,h.1]

theorem commute (hc : IsChannel Ψ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (a : Copies Ψ A) (b : Copies Ψ B) : Commute A B := by
  obtain ⟨L,hl,he⟩ := solve ha hb
  have h := central hc (ha.add hb) hl (a.add b) (by rw [he];exact a)
  have hr : Commute L (A+B) := h
  have hs : Commute A (A+B) := by
    nth_rw 1 [← he]
    exact (hr.mul_left (Commute.refl _)).add_left ((Commute.refl _).mul_left hr)
  simpa [Commute,SemiconjBy,mul_add,add_mul] using hs


end
end Theory.Broadcast
