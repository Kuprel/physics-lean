import math.ThermalLevels

/-!
# Entropy costs at quadratic excitation scales

A and B are any sequences of integer levels whose values divided by
s² have positive limits. The cost of recording both totals is sublinear
in s. This also permits rounding and bounded shifts of the target.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Real Filter Topology

def Quadratic (A : ℕ → ℕ) (E : ℝ) :=
  Tendsto (fun s : ℕ => (A s : ℝ)/(s:ℝ)^2) atTop (𝓝 E)

def level (n : ℕ) (A : ℕ → ℕ) (s : ℕ) := (A s : ℝ) - n/48

def rate (n : ℕ) (A B : ℕ → ℕ) (s : ℕ) :=
  log ((fixed n (A s) (B s)).ncard : ℝ) / s

variable {n : ℕ} {A B : ℕ → ℕ} {E F x : ℝ}

theorem squares : Tendsto (fun s : ℕ => (s:ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem Quadratic.shifted (a : Quadratic A E) (c : ℝ) :
    Tendsto (fun s => ((A s:ℝ) + c)/(s:ℝ)^2) atTop (𝓝 E) := by
  unfold Quadratic at a
  simp_rw [add_div]
  simpa only [add_zero] using a.add (squares.const_div_atTop c)

theorem Quadratic.levels (a : Quadratic A E) (n : ℕ) :
    Tendsto (fun s : ℕ => level n A s/(s:ℝ)^2) atTop (𝓝 E) := by
  simpa only [level,sub_eq_add_neg] using a.shifted (-((n:ℝ)/48))

theorem Quadratic.large (a : Quadratic A E) (he : 0 < E) (n : ℕ) :
    Tendsto (level n A) atTop atTop := by
  apply ((a.levels n).pos_mul_atTop he squares).congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact div_mul_cancel₀ _ (by positivity : (s:ℝ)^2 ≠ 0)

theorem log_scale :
    Tendsto (fun s : ℕ => log (s:ℝ)/s) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem Quadratic.record (a : Quadratic A E) (he : 0 < E) :
    Tendsto (fun s : ℕ => log ((A s:ℝ)+1)/s) atTop (𝓝 0) := by
  have b := ((a.shifted 1).log he.ne').div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := b.add (log_scale.const_mul 2)
  rw [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [log_div (by positivity) (by positivity),log_pow]
  push_cast
  ring

theorem negligible (n : ℕ) (a : Quadratic A E) (b : Quadratic B F) (he : 0 < E) (hf : 0 < F) :
    Tendsto (fun s : ℕ => overhead n (A s) (B s)/s) atTop (𝓝 0) := by
  have c := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log (32^n))
  simp_rw [overhead,add_div]
  simpa only [zero_add] using (c.add (a.record he)).add (b.record hf)

theorem room (a : Quadratic A E) (h : x < E) (n : ℕ) {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ s : ℕ in atTop, (s:ℝ)^2*x + 4*w s*((s:ℝ)^2*x) + 3*n ≤ A s := by
  obtain ⟨y,hx,hy⟩ := exists_between h
  have e := (((hw.const_mul 4).mul_const x).const_add x).add
    (squares.const_div_atTop (3*n))
  rw [mul_zero,zero_mul,add_zero,add_zero] at e
  unfold Quadratic at a
  filter_upwards [e.eventually (gt_mem_nhds hx),a.eventually (lt_mem_nhds hy),
    eventually_gt_atTop 0] with s u v hs
  have j := (lt_trans u v).le
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (s:ℝ)^2),add_mul,div_mul_cancel₀ _ (by positivity)] at j
  linarith only [j]

end
end Theory.ThermalCircle.Exact
