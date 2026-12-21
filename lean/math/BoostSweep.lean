import math.BoostCone

/-!
# Moving the time component through all larger energies

For any fixed four-vector of positive energy at least one of two
opposite boosts raises it past any prescribed value. Continuity then
gives a boost attaining the value exactly.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

def energy (s : ℝ) (p : V) := B s p 3

theorem expression (s : ℝ) (p : V) : energy s p = cosh s * p 3 + sinh s * p 0 :=
  last s p

theorem continuous_energy : Continuous (fun z : ℝ × V => energy z.1 z.2) := by
  simp_rw [expression]
  fun_prop

theorem axis_zero (p : V) : energy 0 p = p 3 := by rw [energy,B_zero]; rfl

theorem opposite (x t r y : ℝ) (h : 0 < t) (w : y * t = 2*r) :
    2*r ≤ cosh y * t + sinh y * x + (cosh (-y) * t + sinh (-y) * x) := by
  rw [cosh_neg,sinh_neg,Real.cosh_eq]
  have b : y ≤ exp y + exp (-y) :=
    (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans
      (le_add_of_nonneg_right (exp_pos _).le))
  linarith only [w,mul_le_mul_of_nonneg_right b h.le]

theorem reach (f : ℝ → ℝ) (c : Continuous f) {r y : ℝ} (e : f 0 ≤ r)
    (a : 2*r ≤ f y + f (-y)) : ∃ s, f s = r := by
  rcases le_or_gt r (f y) with b|b
  · exact intermediate_value_univ₂ (a := 0) (b := y) (g := fun _ => r) c continuous_const e b
  exact intermediate_value_univ₂ (a := 0) (b := -y) (g := fun _ => r) c continuous_const e
    (show r ≤ f (-y) by linarith only [a,b])

theorem sweep {p : V} (h : 0 < p 3) {r : ℝ} (u : p 3 ≤ r) : ∃ s, energy s p = r := by
  let y := 2*r/p 3
  have a : 2*r ≤ energy y p + energy (-y) p := by
    rw [expression,expression]
    exact opposite _ _ _ _ h (div_mul_cancel₀ _ h.ne')
  have c : Continuous (fun s => energy s p) := by
    simp_rw [expression]
    fun_prop
  exact reach (fun s => energy s p) c (y := y) ((axis_zero p).trans_le u) a

end
end Theory.BoostAxis
