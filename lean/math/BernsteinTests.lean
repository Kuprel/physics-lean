import math.BernsteinMean

/-!
# Positivity of a function from its grid differences

For each strictly positive start test every step size and every
order. The value at zero can be undefined in the physical problem.
All approximations start strictly inside the domain.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology WilsonHankel

variable {F : ℝ → ℝ} {t : ℝ}

def GridDrops (F : ℝ → ℝ) := ∀ h : ℝ, 0 ≤ h → AllDrops (fun i : ℕ => F (i*h))

theorem GridDrops.bound (d : GridDrops F) (x : ℝ) (p : 0 ≤ x) : |F x| ≤ F 0 := by
  have q := d x p
  have a := q 0 1
  have b := q.later 0 (show 0 ≤ (1:ℕ) by decide)
  simp only [drop_zero,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul] at a b
  exact (abs_of_nonneg a).le.trans b

def approx (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  walkValue (fun i : ℕ => F (i*(n:ℝ)⁻¹)) (stay t n) (n^2) 0

theorem GridDrops.approx_positive (d : GridDrops F) (n : ℕ) : Positive (approx F n) := by
  have b : 0 ≤ (n:ℝ)⁻¹ := by positivity
  exact walk_positive (d _ b) b (n^2) 0 0

theorem GridDrops.approx_limit (d : GridDrops F) (p : 0 < t) (c : ContinuousAt F t) :
    Tendsto (fun n => approx F n t) atTop (𝓝 (F t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨C,r⟩ := quadratic_error c p.le d.bound (half_pos e)
  have m := (spread_limit t).const_mul C
  rw [mul_zero] at m
  filter_upwards [m.eventually (gt_mem_nhds (half_pos e))] with n q
  have k := walk_error (f:=fun i : ℕ => F (i*(n:ℝ)⁻¹)) (stay_bounds p n).1
    (stay_bounds p n).2 (h:=(n:ℝ)⁻¹) (fun i => r _ (by positivity)) (n^2) 0
  rw [Real.dist_eq]
  exact lt_of_le_of_lt k (by linarith only [q])

theorem GridDrops.positive (d : GridDrops F) (c : ∀ t, 0 < t → ContinuousAt F t) : Positive F :=
  limit (l:=atTop) (f:=approx F) (Eventually.of_forall d.approx_positive)
    (fun t p => d.approx_limit p (c t p))

theorem positive_of_drops (d : ∀ b : ℝ, 0 < b → GridDrops (fun t => F (t+b)))
    (c : ∀ r, 0 < r → ContinuousAt F r) : Positive F := by
  apply limit (l:=𝓝[>] (0:ℝ)) (f:=fun b t => F (t+b))
  · filter_upwards [eventually_mem_nhdsWithin] with b v
    have p : 0 < b := v
    exact (d b p).positive fun t q => (c _ (add_pos q p)).comp (f:=fun t : ℝ => t+b) (x:=t) (continuousAt_id.add_const b)
  intro r p
  have a := (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_add r
  rw [add_zero] at a
  exact (c r p).tendsto.comp a

end
end Theory.LaplaceTests
