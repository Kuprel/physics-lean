import math.EventOrbitSensitivity

/-!
# From probability errors to operator errors

A common lower bound on the probabilities being compared is essential
for passing from absolute errors to errors of their logarithms.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Real
open scoped Matrix.Norms.Operator NNReal

variable {d e : ℝ}

def Within (d e x y : ℝ) := d ≤ x ∧ d ≤ y ∧ |x-y| ≤ e

theorem cost_error {x y : ℝ} (a : 0 < d) (h : Within d e x y) :
    |Relational.cost x - Relational.cost y| ≤ e/(d*π) := by
  have b := (abs_nonneg _).trans h.2.2
  obtain ⟨p,q,r⟩ := h
  have l (u v : ℝ) (hu : d ≤ u) (hv : d ≤ v) (k : u-v ≤ e) :
      log u - log v ≤ e/d := by
    have hp := a.trans_le hu
    have hq := a.trans_le hv
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    rw [div_sub_one hq.ne']
    exact (div_le_div_of_nonneg_right k hq.le).trans
      (div_le_div_of_nonneg_left b a hv)
  obtain ⟨u,v⟩ := abs_sub_le_iff.mp r
  rw [Relational.cost,Relational.cost,← sub_div,neg_sub_neg,abs_div,abs_of_pos pi_pos,
    ← div_div]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨l y x q p v,l x y p q u⟩) pi_pos.le

variable {m : ℕ}

theorem row_sum (X : Screen m) (i : Fin m) : ∑ j, |X i j| ≤ ‖X‖ := by
  have h := Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (Finset.mem_univ i)
  rw [Matrix.linfty_opNorm_def]
  simpa only [NNReal.coe_sum,coe_nnNorm,Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

theorem norm_bound (X : Screen m) (b : 0 ≤ e) (k : ∀ i j, |X i j| ≤ e) :
    ‖X‖ ≤ m*e := by
  let r : ℝ≥0 := ⟨m*e,by positivity⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,coe_nnNorm,Real.norm_eq_abs]
  exact (Finset.sum_le_sum (fun j _ => k i j)).trans (by simp [r]; exact le_rfl)

structure Nearby (d e : ℝ) (p q : Report m) : Prop where
  ref : ∀ i, Within d e (p.base i) (q.base i)
  pos : ∀ i j, Within d e (p.position i j) (q.position i j)
  mom : ∀ i j, Within d e (p.momentum i j) (q.momentum i j)

variable {p q : Report m}

theorem Nearby.bounds (h : Nearby d e p q) (a : 0 < d) (b : 0 ≤ e) :
    ‖p.A-q.A‖ ≤ m*(e/(d*π)) ∧ ‖p.B-q.B‖ ≤ m*(e/(d*π)) := by
  constructor
  · apply norm_bound _ (by positivity)
    intro i j
    have u := abs_le.mp (cost_error a (h.ref i))
    have v := abs_le.mp (cost_error a (h.mom i j))
    simp only [Matrix.sub_apply,Report.A,Matrix.of_apply]
    rw [abs_le]
    constructor <;> linarith
  · apply norm_bound _ (by positivity)
    intro i j
    have u := abs_le.mp (cost_error a (h.ref i))
    have v := abs_le.mp (cost_error a (h.pos i j))
    simp only [Matrix.sub_apply,Report.B,Matrix.of_apply]
    rw [abs_le]
    constructor <;> linarith

def Tolerance (d e : ℝ) (p q : Record m) :=
  Nearby d e p.1 q.1 ∧ Nearby d e p.2 q.2

theorem Tolerance.close {p q : Record m} (h : Tolerance d e p q) (a : 0 < d) (b : 0 ≤ e) :
    Close p q (m*(e/(d*π))) :=
  ⟨(h.1.bounds a b).1,(h.1.bounds a b).2,(h.2.bounds a b).1,(h.2.bounds a b).2⟩

end
end Theory.JacobiEvolution.Coupled.Full
