import math.OverlapSpectral
import math.OverlapSmall

/-!
# A necessary inequality for every pair of qubit states

Combining transition weights in both eigenbases allows for arbitrary
relative orientation. The hypotheses include singular states.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

theorem convert_table (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ D : Table, D.overlap = quantumAffinity ρ σ ∧
      D.U = petz ρ σ (3/4) ∧ D.V = petz σ ρ (3/4) ∧ D.penalty =
      9*petz ρ σ (3/4) + 16*petz σ ρ (3/4) - 24*quantumAffinity ρ σ := by
  obtain ⟨P,Q,W,h,k,r,s,n,c,d⟩ := eig_sum p q t u
  have l (i) : P i ≤ 1 := (single_le_sum (f:=P) (fun j _ => h j) (mem_univ i)).trans_eq r
  have j (i) : Q i ≤ 1 := (single_le_sum (f:=Q) (fun j _ => k j) (mem_univ i)).trans_eq s
  have x i := fourth_prop (h i)
  have y i := fourth_prop (k i)
  have m : ∑ b, ∑ a, W a b * fourth (P a) ^4 = 1 := by
    have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [fun i => (x i).2.1,id_eq,mul_one,Complex.one_re] using e.symm
  have o : fourth (Q 0)^4 + fourth (Q 1)^4 = 1 := by
    rw [(y 0).2.1,(y 1).2.1,← Fin.sum_univ_two]
    exact s
  let D : Table := ⟨fourth ∘ P,fourth ∘ Q,W,fun i => (x i).1,
    fun i => Real.rpow_le_one (h i) (l i) (by norm_num),
    fun i => (y i).1,fun i => Real.rpow_le_one (k i) (j i) (by norm_num),n,c,m,o⟩
  have a : D.overlap = quantumAffinity ρ σ := by
    rw [quantumAffinity,d]
    unfold Table.overlap Table.F
    simp only [D,Function.comp_apply,fun i => (x i).2.2.1,fun j => (y j).2.2.1]
  refine ⟨D,a,?_,?_,?_⟩
  · rw [petz,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Table.U]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by
      change W i b * (fourth (P i)^3 * fourth (Q b)) = _
      rw [(x i).2.2.2]
      rfl
  · rw [petz,Matrix.trace_mul_comm,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Table.V]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by
      change W i b * (fourth (P i) * fourth (Q b)^3) = _
      rw [(y b).2.2.2]
      rfl
  rw [petz,petz,Matrix.trace_mul_comm (power σ _),power,power,power,power,
    show 1-(3/4:ℝ) = 1/4 by norm_num,d,d,← a]
  rw [Table.penalty,Table.overlap,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Table.T,Table.F,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [D,Function.comp_apply,cell,← (x a).2.2.2,← (y b).2.2.2]
  change W a b * _ = 9*(W a b*(fourth (P a)^3*fourth (Q b))) +
    16*(W a b*(fourth (P a)*fourth (Q b)^3)) - _
  ring

theorem floor (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    min (9/20-quantumAffinity ρ σ) (49/50*(quantumAffinity ρ σ-1/16)) ≤
      9*petz ρ σ (3/4) + 16*petz σ ρ (3/4) - 24*quantumAffinity ρ σ := by
  obtain ⟨D,i,_,_,j⟩ := convert_table p q t u
  simpa only [i,j] using D.qubit_floor

theorem witness (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (a : (1-3/200)*(1/4) ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+3/200)*(1/3))
    (c : petz σ ρ (3/4) ≤ (1+3/200)*(3/16)) : False :=
  (floor p q t u).not_gt (noise a b c)


theorem qubit (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    0 ≤ petz ρ σ (3/4) ∧
      quantumAffinity ρ σ ≤ petz ρ σ (3/4)^2 + 6/5*petz σ ρ (3/4) := by
  obtain ⟨D,i,j,k,_⟩ := convert_table p q t u
  rw [← i,← j,← k]
  exact ⟨sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (D.nn b a)
    (mul_nonneg (pow_nonneg (D.lo b) _) (D.low a)),D.simple⟩

end
end Theory.OverlapDimension
