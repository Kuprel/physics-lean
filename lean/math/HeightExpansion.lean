import math.HeightMonotone

/-!
# Comparing complex amplitudes through first order in inverse squared height
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

def Expansion (f : ℝ → ℂ) (A b : ℂ) :=
  Tendsto (fun y : ℝ => (y:ℂ)^2 * (f y - A)) atTop (𝓝 (b*A))

variable {f g : ℝ → ℂ} {A B b c : ℂ}

theorem Expansion.limit (h : Expansion f A b) : Tendsto f atTop (𝓝 A) := by
  have v : Tendsto (fun y : ℝ => (y^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have w := Complex.continuous_ofReal.continuousAt.tendsto.comp v
  unfold Expansion at h
  have r := (w.mul h).add_const A
  simp only [Complex.ofReal_zero,zero_mul,zero_add] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  have a := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_pow,inv_mul_cancel_left₀
    (pow_ne_zero 2 a),sub_add_cancel]

theorem Expansion.nonzero (h : Expansion f A b) (a : A ≠ 0) : ∀ᶠ y in atTop, f y ≠ 0 :=
  h.limit.eventually_ne a

theorem Expansion.mul (h : Expansion f A b) (r : Expansion g B c) :
    Expansion (fun y => f y * g y) (A*B) (b+c) := by
  have v := r.limit
  unfold Expansion at *
  have t := (h.mul v).add (r.const_mul A)
  rw [show b*A*B+A*(c*B) = (b+c)*(A*B) by ring] at t
  apply t.congr
  intro y
  ring

theorem Expansion.div_const (h : Expansion f A b) (x : ℂ) :
    Expansion (fun y => f y / x) (A/x) b := by
  unfold Expansion at *
  have w := h.div_const x
  rw [mul_div_assoc] at w
  apply w.congr
  intro y
  ring

theorem Expansion.congr (h : Expansion f A b) (e : f =ᶠ[atTop] g) : Expansion g A b := by
  unfold Expansion at *
  apply h.congr'
  filter_upwards [e] with y hy
  rw [hy]

theorem difference (h : Expansion f A b) (r : Expansion g A c) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 * (f y - g y)) atTop (𝓝 ((b-c)*A)) := by
  unfold Expansion at *
  rw [sub_mul]
  exact (h.sub r).congr fun _ => by ring

theorem quotient (h : Expansion f A b) (r : Expansion g A c) (a : A ≠ 0) :
    Expansion (fun y => f y / g y) 1 (b-c) := by
  have v := (difference h r).div r.limit a
  rw [mul_div_cancel_right₀ _ a] at v
  rw [Expansion,mul_one]
  apply v.congr'
  filter_upwards [r.nonzero a] with y hy
  rw [Pi.div_apply]
  field_simp

end
end Theory.Giant.Sea.Height
