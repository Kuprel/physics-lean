import math.BMNCutoffGap

/-!
# Moving the trial energy inside the three cutoff sums
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Modes Filter Topology Finset
variable {ι : Type*} {F : Filter ι} {g : ℝ} {n : ℕ}
variable {M : ι → ℕ} {e : ι → ℝ}

def count (M : ℕ) := (M:ℝ)+1

theorem count_pos (M : ℕ) : 0 < count M := by unfold count; positivity

theorem count_grows : Tendsto count atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-- A bound for the absolute sum at the single free energy controls
the limit at any sequence of energies approaching it. -/
theorem transport (hg : 0 < g) (hM : Tendsto M F atTop)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) {f k : ℕ → ℝ} {q : ℕ → ℝ}
    (hq : ∀ m, 0 < q m) {a b : ℝ}
    (u : Tendsto (fun m => total m g n (bulkEnergy g n) f k/q m) atTop (𝓝 a))
    (v : Tendsto (fun m => absolute m g n f k/q m) atTop (𝓝 b)) :
    Tendsto (fun i => total (M i) g n (e i) f k/q (M i)) F (𝓝 a) := by
  obtain ⟨d,hd,s⟩ := separation hg n
  have h := (((he.sub_const (bulkEnergy g n)).abs.div_const d).mul (v.comp hM))
  rw [sub_self,abs_zero,zero_div,zero_mul] at h
  have t : Tendsto (fun i => total (M i) g n (e i) f k/q (M i) -
      total (M i) g n (bulkEnergy g n) f k/q (M i)) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Metric.tendsto_nhds.mp he d hd] with i hi
    rw [Real.dist_eq] at hi
    simp only [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (hq _),Function.comp_def,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sum_bound hd s hi _ _ _) (hq _).le
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using t.add (u.comp hM)

theorem cesaro {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun M => (∑ m ∈ range (M+1), f m)/count M) atTop (𝓝 a) := by
  simpa only [Function.comp_def,count,Nat.cast_add,Nat.cast_one,div_eq_inv_mul] using
    h.cesaro.comp (tendsto_add_atTop_nat 1)

theorem quadratic_sum {f : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 a)) :
    Tendsto (fun M => (∑ m ∈ range (M+1), f m)/count M^2) atTop (𝓝 (a/2)) := by
  simpa only [Function.comp_def,count,Nat.cast_add,Nat.cast_one] using
    (accumulated h).comp (tendsto_add_atTop_nat 1)

end
end Theory.PlaneWave.Cutoff
