import math.HeightForecast

/-!
# Recovering a charge difference from transition probabilities
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

theorem conditional {P : Panel} (h : Resolved P) :
    ∃ r s : ℝ, port P.x P.y = some r ∧ port P.z P.w = some s ∧
      0 < s ∧ s < r ∧ r < 1 := by
  have x : 0 < ‖P.x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h.1.1)
  have y : 0 < ‖P.y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h.1.2.1)
  have z : 0 < ‖P.z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h.1.2.2.1)
  have w : 0 < ‖P.w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h.1.2.2.2)
  have a := add_pos x y
  have b := add_pos z w
  rw [port,port,ite_eq_right a.ne',ite_eq_right b.ne']
  refine ⟨_,_,rfl,rfl,div_pos z b,(div_lt_div_iff₀ b a).mpr ?_,(div_lt_one a).mpr ?_⟩
  · linarith only [h.2.2.2.2]
  exact lt_add_of_pos_right _ y

def estimateGap (N a b : ℕ) (y : ℝ) (P : Panel) :=
  y^2 * (‖P.ratio‖^2-1) / (2*contrast N a b)

variable {N k l a b : ℕ} [NeZero N]

theorem recover (h : k ≤ N) (g : l ≤ N) (u : 2 ≤ a) (v : 2 ≤ b)
    (d : a+b ≤ k) (e : k < l) (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1)
    {r s m n : ℝ → ℂ} (hr : ∀ᶠ y in atTop, r y ≠ 0 ∧ s y ≠ 0 ∧ m y ≠ 0 ∧ n y ≠ 0) :
    Tendsto (fun y => estimateGap N a b y
      ((matrixExperiment h g a b y).adjust (r y) (s y) (m y) (n y))) atTop
      (𝓝 ((l:ℝ)-k)) := by
  have t := (power_growth (ratio h g u v d e x z)).div_const (2*contrast N a b)
  have p := (separates N u v).ne'
  rw [gap,show 2*(((l:ℝ)-k)*contrast N a b)/(2*contrast N a b) = (l:ℝ)-k by field_simp] at t
  apply t.congr'
  filter_upwards [calibrated h g u v d e x z hr] with y hy
  have q := hy.1
  unfold Panel.read at q
  split at q
  next =>
    rw [estimateGap,Option.some.inj q]
  contradiction

theorem physical_eight :
    Tendsto (fun Y : ℝ => (Y:ℂ)^2 * ((exampleEight (height 8 Y)).ratio-1)) atTop
      (𝓝 (10981/13104)) := by
  have b : Tendsto (height 8) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < Real.sqrt (8:ℕ))
  have t := (example_eight.1.comp b).div_const 8
  rw [show ((10981:ℂ)/1638)/8 = 10981/13104 by norm_num] at t
  apply t.congr
  intro Y
  rw [Function.comp_apply,← Complex.ofReal_pow,height_sq]
  push_cast
  ring

end
end Theory.Giant.Sea.Height
