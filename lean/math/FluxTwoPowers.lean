import math.FluxTwoCircles

/-!
# Realizing two ordered powers with one position measure

At consecutive starting exponents, the order restriction is
sufficient. The same two circles give finite moments of all orders
and orthogonal angular states. Their radii and one common coupling
are chosen from the two target powers.
-/
namespace Theory.Droplet.SingleCoordinate
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

variable {s X Y : ℝ}

theorem choose_radius (p : 0 < X) (e : X ≤ Y) :
    ∃ s : ℝ, 0 < s ∧ 2*Y*s = X*(1+s^2) := by
  let x := Y/X
  have u : 1 ≤ x := (one_le_div p).2 e
  have v : 0 ≤ x^2-1 := by nlinarith
  let t := Real.sqrt (x^2-1)
  have a : t^2 = x^2-1 := Real.sq_sqrt v
  have b : 0 ≤ t := Real.sqrt_nonneg _
  refine ⟨x+t,by linarith,?_⟩
  have w : Y = x*X := (div_mul_cancel₀ _ p.ne').symm
  rw [w]
  linear_combination -X * a

theorem ratios (h : 0 < s) (m : ℕ) :
    mass (mixture m s) (m+2) / mass (mixture m s) m = 2*s^2/(1+s^2) ∧
    mass (mixture m s) (m+1+2) / mass (mixture m s) (m+1) = s := by
  simp only [mixture_mass h, pow_add, pow_one]
  constructor <;> field_simp <;> ring

theorem realization (m : ℕ) (p : 0 < X) (e : X ≤ Y) :
    ∃ (μ : Measure ℂ) (c : ℂ), (∀ i, State μ i) ∧
      (∀ j k : ℕ, j ≠ k → (∫ z, conj (z^j) * z^k ∂μ) = 0) ∧
      ‖signal μ m 2 c 1 1‖^2 = X ∧ ‖signal μ (m+1) 2 c 1 1‖^2 = Y := by
  obtain ⟨s,h,a⟩ := choose_radius p e
  let c : ℂ := Real.sqrt (Y/s)
  have t : ‖c‖^2 = Y/s := by
    have := p.trans_le e
    rw [show c = (Real.sqrt (Y/s):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (by positivity)]
  refine ⟨mixture m s,c,mixture_state h m,fun _ _ d => mixture_cross d m s,?_⟩
  rw [power (mixture_state h m _) (mixture_state h m _) c one_ne_zero one_ne_zero,
    power (mixture_state h m _) (mixture_state h m _) c one_ne_zero one_ne_zero,
    (ratios h m).1,(ratios h m).2,t,div_mul_cancel₀ _ h.ne']
  refine ⟨?_,rfl⟩
  field_simp
  linarith

end
end Theory.Droplet.SingleCoordinate
