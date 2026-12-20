import math.BMNThreeUnits

/-!
# The cubic coefficient of a true level at each admissible mode
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Filter Topology
variable {J n : ℕ} {f : ℝ → ℝ}

theorem cubic_of_rate {c : ℝ}
    (h : Tendsto (fun g => (f g-quadratic J n g)/g^3) (𝓝[>] 0) (𝓝 c)) :
    Bethe.Cubic J n f c := by
  have l : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have d : Tendsto (fun g => (f g-g*firstCoeff J n)/g^2) (𝓝[>] 0)
      (𝓝 (secondCoeff J n)) := by
    have r := (l.mul h).const_add (secondCoeff J n)
    rw [zero_mul,add_zero] at r
    apply r.congr'
    filter_upwards [self_mem_nhdsWithin] with g hg
    change 0 < g at hg
    rw [quadratic]
    field_simp
    ring
  refine ⟨⟨?_,d⟩,h⟩
  have r := (l.mul d).const_add (firstCoeff J n)
  rw [zero_mul,add_zero] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  field_simp
  ring

theorem cubic_of_bound {c C : ℝ}
    (h : ∀ᶠ g in 𝓝[>] (0:ℝ), |f g-(quadratic J n g + g^3*c)| ≤ C*g^4) :
    Bethe.Cubic J n f c := by
  have l : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have u : Tendsto (fun g => C*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using l.const_mul C
  apply cubic_of_rate
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h,self_mem_nhdsWithin] with g hg gp
  change 0 < g at gp
  rw [Real.norm_eq_abs,show (f g-quadratic J n g)/g^3-c =
    (f g-(quadratic J n g+g^3*c))/g^3 by field_simp; ring,
    abs_div,abs_of_pos (by positivity : 0 < g^3),div_le_iff₀ (by positivity)]
  exact hg.trans_eq (by ring)

theorem branch (hJ : 2 ≤ J) (h : 2*n ≤ J) :
    ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Bethe.Cubic J n f (Bethe.thirdCoeff J n 0) := by
  have r (g : ℝ) : ∃ a, |g| ≤ window J n →
      Actual J g a ∧ |a-(quadratic J n g+g^3*Bethe.thirdCoeff J n 0)| ≤ constant J n*|g|^4 := by
    by_cases e : |g| ≤ window J n
    · obtain ⟨a,ha⟩ := certified hJ h e
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun p => (e p).elim⟩
  choose f hf using r
  have a : ∀ᶠ g in 𝓝[>] (0:ℝ), Actual J g (f g) ∧
      |f g-(quadratic J n g+g^3*Bethe.thirdCoeff J n 0)| ≤ constant J n*g^4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (window_pos hJ h))] with g hp hl
    change 0 < g at hp
    change g < window J n at hl
    simpa only [abs_of_pos hp] using hf g (by rw [abs_of_pos hp]; exact hl.le)
  exact ⟨f,a.mono fun _ k => k.1,cubic_of_bound (C := constant J n) (a.mono fun _ k => k.2)⟩

end
end Theory.PlaneWave.ThreeLoop
