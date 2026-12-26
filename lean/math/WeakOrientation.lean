import math.WeakReadings
import math.WeakDoublet

/-!
# Coordinate choices in the weak sector

An arbitrary nonzero complex doublet admits a special unitary frame
in which its first entry vanishes and its second entry is positive.
The sign of the weak drive is fixed by orienting its real parameter.
-/
namespace Theory.WeakReadings
noncomputable section
open Matrix WeakDoublet
open scoped ComplexConjugate

private theorem orient_pair (a b : ℂ) (r : ℝ) (hr : 0 < r)
    (h : a * conj a + b * conj b = (r : ℂ)^2) :
    ∃ U : WeakDoublet.Mat, Uᴴ * U = 1 ∧ U.det = 1 ∧ U *ᵥ ![a,b] = vacuum r := by
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let U : WeakDoublet.Mat := !![b / r,-a / r;conj a / r,conj b / r]
  refine ⟨U,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      field_simp <;> ring_nf <;> linear_combination h
  · rw [Matrix.det_fin_two]
    simp [U]
    field_simp
    linear_combination h
  · funext i
    fin_cases i <;> simp [U,mulVec,dotProduct,Fin.sum_univ_two,vacuum] <;>
      field_simp <;> ring_nf <;> linear_combination h

theorem orient_doublet (v : WeakDoublet.Vec) (h : v ≠ 0) :
    ∃ (r : ℝ) (U : WeakDoublet.Mat), 0 < r ∧ Uᴴ * U = 1 ∧ U.det = 1 ∧
      U *ᵥ v = vacuum r := by
  have pos : 0 < ‖v 0‖^2 + ‖v 1‖^2 := by
    by_cases a : v 0 = 0
    · have b : v 1 ≠ 0 := fun b => h (by funext i; fin_cases i <;> simp [a,b])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr b))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr a)) (sq_nonneg _)
  let r := Real.sqrt (‖v 0‖^2 + ‖v 1‖^2)
  have hr := Real.sqrt_pos.mpr pos
  have eq : v 0 * conj (v 0) + v 1 * conj (v 1) = (r : ℂ)^2 := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add,← Complex.ofReal_pow,Real.sq_sqrt pos.le]
  obtain ⟨U,hu,hd,hv⟩ := orient_pair _ _ _ hr eq
  have e : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  rw [e] at hv
  exact ⟨r,U,hr,hu,hd,hv⟩

/-- Either direction of a nonzero linear scale can be used as positive. -/
theorem orient_gain (w : ℝ → ℝ) (linear : ∀ r, w r = w 1 * r) (h : w 1 ≠ 0) :
    ∃ s g : ℝ, s^2 = 1 ∧ 0 < g ∧ ∀ r, w (s*r) = g*r := by
  rcases lt_or_gt_of_ne h with neg | pos
  · refine ⟨-1,-w 1,by norm_num,neg_pos.mpr neg,fun r => ?_⟩
    rw [linear (-1*r)]
    ring
  · exact ⟨1,w 1,one_pow _,pos,fun r => by rw [one_mul]; exact linear r⟩

/-- Parametrize a particular massless direction without any physical input. -/
def axial : Direction := fun _ _ r => ![r,0,0]

theorem onShell_axial : onShell axial := by
  intro u φ r
  simp [axial]

/-- Once the spins are summed, a choice of direction carries no information. -/
theorem events_axial (d : Direction) (h : onShell d) (M c ε : ℝ) :
    events M c ε d = events M c ε axial := by
  rw [isotropic h,isotropic onShell_axial]

end
end Theory.WeakReadings
