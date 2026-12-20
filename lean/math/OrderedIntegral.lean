import math.OrderedPrimitives

/-!
# Continuous positive weights

Construct the primitive coordinatewise and control it by a bound
on the entries of the input row. No estimates of derivatives of
the weights are needed.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

def integrate (p : ℝ → ℝ) (F : ℝ → Row) (t : ℝ) : Row :=
  fun i => ∫ s in (0:ℝ)..t, p s * F s i

variable {p : ℝ → ℝ} {F : ℝ → Row} {t T B M : ℝ}

theorem integrate_zero (p : ℝ → ℝ) (F : ℝ → Row) : integrate p F 0 = 0 := by
  funext i
  simp [integrate]

theorem integrate_derivative (hp : Continuous p) (hf : Continuous F) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => integrate p F s i) (p t * F t i) t := by
  have c : Continuous (fun s => p s * F s i) :=
    hp.mul ((continuous_apply _).comp hf)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem integrate_cont (hp : Continuous p) (hf : Continuous F) :
    Continuous (integrate p F) :=
  continuous_pi (fun i => continuous_iff_continuousAt.mpr fun t =>
    (integrate_derivative hp hf i t).continuousAt)

theorem integrate_primitive (hp : Continuous p) (hf : Continuous F) :
    Primitive F (integrate p F) p := by
  refine ⟨integrate_zero p F,?_⟩
  intro t v
  have k (i : Fin 3) := (integrate_derivative hp hf i t).mul_const (v i)
  apply (((k 0).fun_add (k 1)).fun_add (k 2)).congr_deriv
  unfold dot
  ring

theorem integrate_bound (hp : Continuous p) (hf : Continuous F)
    (p₀ : 0 ≤ M) (b₀ : 0 ≤ B) (m : ∀ t ∈ Icc 0 T, |p t| ≤ M)
    (b : ∀ t ∈ Icc 0 T, Bounded B (F t)) (h : t ∈ Icc 0 T) :
    Bounded (M*B*T) (integrate p F t) := by
  intro i
  rcases h.1.eq_or_lt with e|e
  · rw [← e,integrate_zero,Pi.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg p₀ b₀) (h.1.trans h.2)
  obtain ⟨s,hs,v⟩ := exists_hasDerivAt_eq_slope (fun s => integrate p F s i)
    (fun s => p s*F s i) e
    (fun s _ => (integrate_derivative hp hf i s).continuousAt.continuousWithinAt)
    (fun s _ => integrate_derivative hp hf i s)
  rw [integrate_zero,Pi.zero_apply,sub_zero,sub_zero,eq_div_iff e.ne'] at v
  have a : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans h.2⟩
  rw [← v,abs_mul,abs_mul,abs_of_pos e]
  exact mul_le_mul (mul_le_mul (m s a) (b s a i) (abs_nonneg _) p₀)
    h.2 h.1 (mul_nonneg p₀ b₀)

end
end Theory.OrderedVolume
