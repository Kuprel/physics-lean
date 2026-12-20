import math.ThermalExactBounds

/-!
# Exact-level asymptotics for the explicit circle spectrum

Fix each of the two energies exactly, on the excitation lattice
above the antiperiodic ground state. There is no energy window in
the statement. The count includes all states at the two levels,
including the other sectors when their energies coincide.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Real Filter Topology

variable {n : ℕ} {A B : ℕ → ℕ} {E F c : ℝ}

theorem inhabited (hn : 0 < n) (a : Quadratic A E) (b : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    ∀ᶠ s in atTop, 0 < (fixed n (A s) (B s)).ncard :=
  (lower hn a b he hf (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mono fun _ h => h.1

theorem growth_scaled (n : ℕ) (E F : ℝ) (hc : 0 < c) :
    growth n (c^2*E) (c^2*F) = c*growth n E F := by
  have d (y : ℝ) : √((n:ℝ)*(c^2*y)/12) = c*√((n:ℝ)*y/12) := by
    rw [show (n:ℝ)*(c^2*y)/12 = c^2*((n:ℝ)*y/12) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  rw [growth,d,d,growth]
  ring

theorem high_energy (hn : 0 < n) (a : Quadratic A E) (b : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (rate n A B) atTop (𝓝 (growth n E F)) := by
  have g : 0 < growth n E F := by unfold growth; positivity
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt zero_lt_one ((div_lt_one g).mpr hy))
    obtain ⟨p,d⟩ := max_lt_iff.mp hc
    have e := (microscopic hn (by positivity : 0 < c^2*E) (by positivity : 0 < c^2*F)).2
    have t := (e.comp (tendsto_natCast_atTop_atTop (R := ℝ))).sub (negligible n a b he hf)
    rw [sub_zero,growth_scaled n E F p] at t
    filter_upwards [lower hn a b he hf p hc',t.eventually (lt_mem_nhds ((div_lt_iff₀ g).mp d))]
      with s h k
    exact lt_of_lt_of_le k h.2
  intro y hy
  filter_upwards [upper hn a b he hf (inhabited hn a b he hf),
    (broad_limit hn a b he hf).eventually (gt_mem_nhds hy)] with s h k
  exact lt_of_le_of_lt h k

theorem integral (A B : ℕ) : Quadratic (fun s => s^2*A+B) A := by
  have e := (squares.const_div_atTop (B:ℝ)).const_add (A:ℝ)
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  push_cast
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem rounded (he : 0 < E) : Quadratic (fun s => ⌊(s:ℝ)^2*E⌋₊) E := by
  have d := (tendsto_nat_floor_div_atTop.comp (squares.atTop_mul_const he)).mul_const E
  rw [one_mul] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply]
  field_simp

end
end Theory.ThermalCircle.Exact
