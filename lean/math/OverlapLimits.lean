import math.OverlapGram

/-!
# Necessary conditions on three readings in every dimension

The same matrix eigenbases represent all three readings, including
when either state has a kernel.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

theorem necessary (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    Allowed (quantumAffinity ρ σ) (petz ρ σ (3/4)) (petz σ ρ (3/4)) := by
  obtain ⟨P,Q,W,h,k,_,_,n,_,d⟩ := eig_sum p q t u
  have x i := fourth_prop (h i)
  have y i := fourth_prop (k i)
  apply gram_allowed (fun i : ι × ι => W i.2 i.1)
    (fun i => fourth (P i.2)) (fun i => fourth (Q i.1))
    (fun i => n i.2 i.1) (fun i => (x i.2).1) (fun i => (y i.1).1)
  · have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [Fintype.sum_prod_type,fun i => (x i).2.1,id_eq,mul_one,Complex.one_re] using e.symm
  · have e := d (fun _ => 1) id
    rw [cfc_id ℝ σ q.isHermitian.isSelfAdjoint,cfc_const_one ℝ ρ,Matrix.one_mul,u] at e
    simpa only [Fintype.sum_prod_type,fun j => (y j).2.1,id_eq,one_mul,Complex.one_re] using e.symm
  · rw [petz,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [(x i).2.2.2]
      rfl
  · rw [quantumAffinity,d,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [(x i).2.2.1,(y j).2.2.1]
  rw [petz,Matrix.trace_mul_comm,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,
    Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [(y j).2.2.2]
    rfl

end
end Theory.OverlapDimension
