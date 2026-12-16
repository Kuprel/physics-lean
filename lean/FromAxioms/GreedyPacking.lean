import FromAxioms.Holevo
import FromAxioms.SchmidtConversion
import FromAxioms.SchumacherCode

/-!
# Orthogonal packing for classical messages with quantum outputs

Work inside an average typical subspace. From its unused part R take the
range of RQ for the next conditional projector Q. The remaining projector
annihilates Q. Consequently the loss is at most the sum of the two losses
and no commutation between the two tests is needed.
-/
namespace FromAxioms.GreedyPacking
open Matrix Holevo
open scoped ComplexOrder
noncomputable section
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
local notation "Op" => Matrix D D ℂ

structure Proj (P : Op) : Prop where
  star : Pᴴ = P
  sq : P * P = P

variable {P R F Q ρ : Matrix D D ℂ}

omit [DecidableEq D] in
theorem Proj.pos (h : Proj P) : P.PosSemidef := by
  simpa only [h.star,h.sq] using posSemidef_self_mul_conjTranspose P

omit [DecidableEq D] in
theorem Proj.rev (hr : Proj R) (hf : Proj F) (e : R * F = F) : F * R = F := by
  simpa [hr.star,hf.star] using congrArg Matrix.conjTranspose e

omit [DecidableEq D] in
theorem Proj.remove (hr : Proj R) (hf : Proj F) (e : R * F = F) : Proj (R-F) := by
  exact ⟨by rw [conjTranspose_sub,hr.star,hf.star],by
    rw [sub_mul,mul_sub,mul_sub,hr.sq,hf.sq,e,hr.rev hf e,sub_self,sub_zero]⟩

theorem Proj.compl (h : Proj P) : Proj (1-P) :=
  (show Proj (1 : Op) from ⟨conjTranspose_one,one_mul _⟩).remove h (one_mul _)

theorem Proj.cost (h : Proj P) : P.trace.re ≤ (P.rank:ℝ) := by
  have b := SchmidtConversion.trace_bound P
  have t := SchmidtConversion.mass_trace P
  rw [h.star,h.sq] at t
  rw [t,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  rw [t,Complex.ofReal_re]
  have hp : 0 ≤ (P.rank:ℝ) := by positivity
  nlinarith

/-- Range projection of a matrix, written as a right multiple of it. -/
theorem range_projection (A : Op) : ∃ B : Op, Proj (A*B) ∧ A*B*A = A := by
  let h := (posSemidef_self_mul_conjTranspose A).isHermitian
  let V : Op := h.eigenvectorUnitary
  let d := h.eigenvalues
  let G := V * Schumacher.spectrum (fun i => (d i)⁻¹) * Vᴴ
  have u : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have spec : A * Aᴴ = V * Schumacher.spectrum d * Vᴴ := h.spectral_theorem
  let f := fun i => d i * (d i)⁻¹
  have eq : A * (Aᴴ * G) = V * Schumacher.spectrum f * Vᴴ := by
    rw [← Matrix.mul_assoc,spec]
    unfold G
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,u,one_mul,← Matrix.mul_assoc (Schumacher.spectrum d)]
    simp [Schumacher.spectrum,diagonal_mul_diagonal,f]
  have on : A * (Aᴴ * G) * (A * Aᴴ) = A * Aᴴ := by
    rw [eq,spec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,u,one_mul,← Matrix.mul_assoc (Schumacher.spectrum f)]
    simp [Schumacher.spectrum,diagonal_mul_diagonal,f]
  have fix : A * (Aᴴ * G) * A = A := by
    apply sub_eq_zero.mp
    rw [← self_mul_conjTranspose_eq_zero,conjTranspose_sub,mul_sub,
      conjTranspose_mul _ A,← Matrix.mul_assoc]
    have z : (A * (Aᴴ * G) * A - A) * Aᴴ = 0 := by
      rw [sub_mul,Matrix.mul_assoc _ A,on,sub_self]
    rw [z,zero_mul,sub_zero]
  refine ⟨Aᴴ * G,⟨?_,?_⟩,fix⟩
  · rw [eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (Schumacher.hermitian f).eq, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc _ A,fix]

theorem take_space (hr : Proj R) (hq : Proj Q) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ F : Op, Proj F ∧ R * F = F ∧ F.trace.re ≤ Q.rank ∧
      (ρ * R).trace.re + (ρ * Q).trace.re - 1 ≤ (ρ * F).trace.re := by
  obtain ⟨B,hf,he⟩ := range_projection (R * Q)
  let F := R * Q * B
  have e : R * F = F := by unfold F; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr.sq]
  have hs := hr.remove hf e
  have kill : (R-F) * Q = 0 := by
    have hh : F * Q = R * Q := by
      calc
        _ = F * (R * Q) := by rw [← Matrix.mul_assoc,hr.rev hf e]
        _ = _ := he
    rw [sub_mul,hh,sub_self]
  have hle := hs.compl.remove hq (by rw [sub_mul,kill,one_mul,sub_zero])
  have bound := (Capacity.trace_mul_posSemidef_nonneg ρ _ hρ hle.pos).1
  rw [mul_sub,mul_sub,mul_one,mul_sub,trace_sub,trace_sub,trace_sub,ht,
    Complex.sub_re,Complex.sub_re,Complex.one_re,Complex.sub_re] at bound
  exact ⟨F,hf,e,hf.cost.trans (by exact_mod_cast
    (rank_mul_le_left (R*Q) B).trans (rank_mul_le_right R Q)),by linarith⟩

variable {p : X → ℝ} {W : X → Matrix D D ℂ}

private theorem select (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (g : X → ℝ) :
    ∃ x, ∑ i, p i * g i ≤ g x := by
  have hn : (Finset.univ : Finset X).Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image Finset.univ g hn
  refine ⟨x, ?_⟩
  calc
    _ ≤ ∑ i, p i * g x := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hm i hi) (hp i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- A covering projector for the average state and a low-rank projector
for each letter suffice. All messages satisfy the same error guarantee. -/
theorem pack (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1)
    {Q : X → Matrix D D ℂ} (hq : ∀ x, Proj (Q x)) (hP : Proj P)
    {u v c a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (havg : 1-u ≤ (average p W * P).trace.re)
    (hcond : 1-v ≤ ∑ x, p x * (W x * Q x).trace.re)
    (hcost : ∀ x, ((Q x).rank : ℝ) ≤ c)
    (hflat : ∀ F : Op, Proj F → P * F = F →
      (average p W * F).trace.re ≤ a * F.trace.re)
    (k : ℕ) :
    ∃ (w : Fin k → X) (E : Fin k → Op) (R : Op),
      (∀ i, (E i).PosSemidef) ∧ Proj R ∧ P * R = R ∧
      R + ∑ i, E i = P ∧ 1-u-k*(a*c) ≤ (average p W * R).trace.re ∧
      ∀ i, 1-(u+v+k*(a*c)) ≤ (W (w i) * E i).trace.re := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,P,fun i => i.elim0,hP,hP.sq,
      by simp,by simpa using havg,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨w,E,R,he,hr,pr,es,ar,rec⟩ := ih
    obtain ⟨x,hx⟩ := select hp hs (fun x => (W x * R).trace.re + (W x * Q x).trace.re)
    simp only [mul_add, Finset.sum_add_distrib, ← average_test] at hx
    obtain ⟨F,hf,rf,cost,b⟩ := take_space hr (hq x) (hw x) (ht x)
    have pf : P * F = F := by
      calc
        _ = P * (R * F) := by rw [rf]
        _ = _ := by rw [← Matrix.mul_assoc,pr,rf]
    have t := (hflat F hf pf).trans (mul_le_mul_of_nonneg_left (cost.trans (hcost x)) ha)
    have pos := mul_nonneg ha hc
    refine ⟨Fin.cons x w,Fin.cons F E,R-F,?_,hr.remove hf rf,
      by rw [mul_sub,pr,pf],?_,?_,?_⟩
    · exact Fin.cases hf.pos he
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← es]
      abel
    · rw [mul_sub,trace_sub,Complex.sub_re,Nat.cast_succ]
      linarith
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
      · linarith
      · linarith [rec j]

/-- The decoder is one joint measurement. Its outcomes are the guessed
messages, with a uniform prior on the input messages. -/
def code (W : X → Op) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (w : Fin k → X) (E : Fin k → Op), (∀ i, (E i).PosSemidef) ∧
    ∑ i, E i = 1 ∧ 1 - ε ≤ ∑ i, Fano.uniform (Fin k) i * (W (w i) * E i).trace.re

omit [Fintype X] in
theorem complete (hw : ∀ x, (W x).PosSemidef) {k : ℕ} (hk : 0 < k)
    {w : Fin k → X} {E : Fin k → Op} {ε : ℝ}
    (he : ∀ i, (E i).PosSemidef) (hs : (1 - ∑ i, E i).PosSemidef)
    (h : ∀ i, 1 - ε ≤ (W (w i) * E i).trace.re) : code W k ε := by
  let j : Fin k := ⟨0,hk⟩
  let T := 1 - ∑ i, E i
  let U := fun i => if j = i then T else 0
  have pos (i) : (U i).PosSemidef := by unfold U; split; exact hs; exact PosSemidef.zero
  refine ⟨w,fun i => E i + U i,fun i => (he i).add (pos i),?_,?_⟩
  · rw [Finset.sum_add_distrib]
    simp [U,T]
  calc
    _ = ∑ i, Fano.uniform (Fin k) i * (1-ε) := by
      rw [← Finset.sum_mul,Fano.uniform_sum (by simpa),one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
      rw [mul_add,trace_add,Complex.add_re]
      exact (h i).trans (le_add_of_nonneg_right
        (Capacity.trace_mul_posSemidef_nonneg _ _ (hw _) (pos i)).1)) (Fano.uniform_nonneg i)

end
end FromAxioms.GreedyPacking
