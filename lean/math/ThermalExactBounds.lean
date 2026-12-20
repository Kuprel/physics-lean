import math.ThermalSequences

/-!
# Upper and lower comparisons for exact degeneracies

For the upper bound, center a window at the exact requested energies.
For every fixed fraction below one, a window at that fraction of the
scale eventually fits in the budget for the injective construction.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Real Filter Topology

variable {n : ℕ} {A B : ℕ → ℕ} {E F c : ℝ}

def broad (hn : 0 < n) (A B : ℕ → ℕ) (s : ℕ) :=
  log ((window hn (level n A s) (level n B s)).ncard : ℝ) / s

theorem broad_limit (hn : 0 < n) (a : Quadratic A E) (b : Quadratic B F)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (broad hn A B) atTop (𝓝 (growth n E F)) := by
  have z := (CardyCount.asymptotic (copies hn rfl) (a.large he n) (b.large hf n)).2
  have g : Tendsto (fun s : ℕ => growth n (level n A s/(s:ℝ)^2)
      (level n B s/(s:ℝ)^2)) atTop (𝓝 (growth n E F)) :=
    (((((a.levels n).const_mul (n:ℝ)).div_const 12).sqrt).add
      ((((b.levels n).const_mul (n:ℝ)).div_const 12).sqrt)).const_mul (2*π)
  have t := z.mul g
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0,(a.large he n).eventually (eventually_gt_atTop 0),
    (b.large hf n).eventually (eventually_gt_atTop 0)] with s hs ha hb
  have p : 0 < (s:ℝ) := by exact_mod_cast hs
  have h := scale_growth n (level n A s/(s:ℝ)^2) (level n B s/(s:ℝ)^2) p
  rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)] at h
  have hg : 0 < growth n (level n A s/(s:ℝ)^2) (level n B s/(s:ℝ)^2) := by
    unfold growth
    positivity
  rw [h,←div_div,div_mul_cancel₀ _ hg.ne']
  rfl

theorem broad_finite (hn : 0 < n) (E F : ℝ) :
    (window hn E F).Finite := by
  let t := spread hn E F
  let y := exp (-1*(E+4*t*E)-1*(F+4*t*F))
  refine WindowCount.finite ((copies hn rfl).finite 1 1 one_pos one_pos) _ y (exp_pos _) ?_
  rintro u ⟨a,b⟩
  change y ≤ exp (-1*plus n u - 1*minus n u)
  unfold y t
  rw [exp_le_exp]
  linarith [(abs_le.mp a).2,(abs_le.mp b).2]

theorem upper (hn : 0 < n) (a : Quadratic A E) (b : Quadratic B F) (he : 0 < E)
    (hf : 0 < F) (pos : ∀ᶠ s in atTop, 0 < (fixed n (A s) (B s)).ncard) :
    ∀ᶠ s in atTop, rate n A B s ≤ broad hn A B s := by
  filter_upwards [pos,(a.large he n).eventually (eventually_ge_atTop 0),
    (b.large hf n).eventually (eventually_ge_atTop 0)] with s hs ha hb
  have z := Set.ncard_le_ncard (upper_window hn (A := A s) (B := B s) ha hb)
    (broad_finite hn _ _)
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast z))
    (by positivity)

theorem lower (hn : 0 < n) (a : Quadratic A E) (b : Quadratic B F) (he : 0 < E)
    (hf : 0 < F) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ s : ℕ in atTop, 0 < (fixed n (A s) (B s)).ncard ∧
      logCount hn (c^2*E) (c^2*F) s - overhead n (A s) (B s)/s ≤ rate n A B s := by
  have e : 0 < c^2*E := by positivity
  have f : 0 < c^2*F := by positivity
  have d := (microscopic hn e f).1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ch : c^2 < 1 := by nlinarith
  have x := room a (mul_lt_of_lt_one_left he ch) n d
  have y := room b (mul_lt_of_lt_one_left hf ch) n d
  filter_upwards [x,y,tendsto_natCast_atTop_atTop.eventually (populated hn e f)] with s i j k
  obtain ⟨p,q⟩ := entropy_bound hn (E := (s:ℝ)^2*(c^2*E)) (F := (s:ℝ)^2*(c^2*F)) i j k.2
  refine ⟨p,?_⟩
  rw [rate,logCount,←sub_div]
  exact div_le_div_of_nonneg_right q (by positivity)

end
end Theory.ThermalCircle.Exact
