import math.DropletTrace

/-!
# Strong recovery on the common polynomial domain

The same estimate controls both orientations. The finite constant
depends only on the input state, the rank and the degree.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory MatrixOscillator Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} {y : ℝ}

theorem orient_norm (b : Bool) (z : ℂ) : ‖orient b z‖ = ‖z‖ := by
  cases b <;> simp [orient]

theorem orient_sub (b : Bool) (z v : ℂ) :
    orient b z - orient b v = orient b (z-v) := by
  cases b <;> simp [orient]

theorem integrable_power (p q : relative n) (k : ℕ) (b : Bool) :
    Integrable (fun z : ℂ => orient b (z^k) * particleSymbol p q z) := by
  have h := Husimi.mixed_integrable (orbital p) (orbital q) 0 k
  simp only [pow_zero,one_mul] at h
  have e : Continuous (fun z : ℂ => orient b (z^k)) := by
    cases b <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  refine h.norm.mono' (e.mul (Husimi.symbol_continuous _ _)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [norm_mul,orient_norm,particleSymbol,le_refl]

theorem integrable_window (p q : relative n) (k : ℕ) (b : Bool) (hy : 0 < y) :
    Integrable (fun z => orient b (window k y z) * particleSymbol p q z) := by
  have h := integrable_power p q k b
  have t := window_continuous k hy
  have e : Continuous (fun z => orient b (window k y z)) := by
    cases b <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  refine h.norm.mono' (e.mul (Husimi.symbol_continuous _ _)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  obtain ⟨a,c⟩ := damping_bounds k hy z
  rw [norm_mul,norm_mul,orient_norm,orient_norm,window,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) c) (norm_nonneg _)

variable [NeZero n]

theorem estimate (q : relative n) (k : ℕ) (b : Bool) (hy : 0 < y) :
    ‖mode n k b y (particleVector n q) - particleVector n (move k b q)‖ ≤
      loss k y * allowance (k+2) q := by
  refine vector_bound (k+2) q _
    (w := fun z => orient b (window k y z) - orient b (z^k)) (loss_nonneg k y) ?_ ?_
  · intro z
    rw [orient_sub,orient_norm]
    exact window_error k hy z
  intro p
  rw [inner_sub_right,mul_sub,mode_pair p q _ _ hy,move_pair,
    ← integral_sub (integrable_window p q k b hy) (integrable_power p q k b)]
  simp only [sub_mul]

theorem strong (q : relative n) (k : ℕ) (b : Bool) :
    Tendsto (fun y => mode n k b y (particleVector n q)) atTop
      (𝓝 (particleVector n (move k b q))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (loss_zero k).mul_const (allowance (k+2) q)
  rw [zero_mul] at h
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hy => estimate q k b hy) h

theorem word (a : Letter n) (w : List (Letter n)) :
    Tendsto (fun y => mode n (order a) a.2 y (particleState w)) atTop
      (𝓝 (particleState (a :: w))) := by
  rcases a with ⟨i,_|_⟩
  · exact strong ⟨particleWord w,particleWord_mem w⟩ _ false
  · exact strong ⟨particleWord w,particleWord_mem w⟩ _ true

end
end Theory.Droplet.Multipole
