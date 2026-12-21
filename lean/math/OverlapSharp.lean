import math.OverlapSeparation
import math.OverlapScales

/-!
# Sharp lower bound for every interlaced list inside (0,1)

For any 2n+1 distinct increasing orders with n ≥ 1 the example has
dimension n+2, strictly positive spectra and commuting matrices.
It excludes every smaller Hilbert space even with independent
relative errors and unrestricted eigenbases.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

universe u
variable {δ : ℝ}

def observed (s : ℝ) :=
  (∃ i ≤ n, s = R.a i) ∨ (∃ i < n, s = R.b i)

theorem nearby (p : 0 < T) (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j)
    (z : 0 ≤ δ) (l : δ < 1) (F : ℝ → ℝ)
    (e : ∀ s, R.observed s →
      (1-δ)*R.value T s ≤ F s ∧ F s ≤ (1+δ)*R.value T s) :
    R.Tracks F (1-δ) ((1+δ)*(n+2:ℝ)) T := by
  intro i h
  have k := R.steps i h
  have r := (k.1.trans k.2).le
  obtain ⟨_,a⟩ := e _ (Or.inl ⟨i,h.le,rfl⟩)
  obtain ⟨b,_⟩ := e _ (Or.inr ⟨i,h,rfl⟩)
  obtain ⟨_,c⟩ := e _ (Or.inl ⟨i+1,h,rfl⟩)
  rw [mul_assoc (1+δ),mul_assoc (1+δ) _ (decay _ _)]
  exact ⟨a.trans (mul_le_mul_of_nonneg_left (R.scale p h le_rfl r x y).2 (by positivity)),
    (mul_le_mul_of_nonneg_left (R.scale p h k.1.le k.2.le x y).1 (sub_nonneg.mpr l.le)).trans b,
    c.trans (mul_le_mul_of_nonneg_left (R.scale p h r le_rfl x y).2 (by positivity))⟩

theorem reading (T s : ℝ) :
    petz (diagR (R.P T)) (diagR (R.Q T)) (1-s) = R.value T s := by
  simp only [diagonal_reading,directed,sub_sub_cancel,one_mul,value,sample]

theorem sharp (h : 0 < n) (z : 0 ≤ δ) (l : δ < 1) :
    ∃ X Y : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℂ,
      X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧ X*Y = Y*X ∧
      (∀ s : ℝ, 0 < petz X Y (1-s)) ∧
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ),
        ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
        (∀ s, R.observed s →
          (1-δ)*petz X Y (1-s) ≤ petz ρ σ (1-s) ∧
          petz ρ σ (1-s) ≤ (1+δ)*petz X Y (1-s)) → n+2 ≤ Fintype.card ι := by
  obtain ⟨T,p,⟨x,y⟩,w⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((R.positive h).and (R.exclusion.{u} h (sub_pos.mpr l) ((1+δ)*(n+2:ℝ))))).exists
  obtain ⟨a,b⟩ := diagonal_state x (by simpa only [one_mul] using (R.totals T).1)
  obtain ⟨c,d⟩ := diagonal_state y (by simpa only [one_mul] using (R.totals T).2)
  refine ⟨_,_,a,c,b,d,?_,fun s => ?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [R.reading,value]
    exact sum_pos (fun j _ => mul_pos (Real.rpow_pos_of_pos (x j) _) (Real.rpow_pos_of_pos (y j) _))
      ⟨.inr 0,mem_univ _⟩
  intro ι _ _ ρ σ a b c d e
  obtain ⟨D⟩ := spectrum a b c d
  simp_rw [R.reading] at e
  exact w _ (R.nearby p x y z l _ e) ι D

end Orders

end
end Theory.OverlapDimension.Bands
