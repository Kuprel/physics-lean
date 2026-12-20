import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The convergent series in the two-excitation dressing phase
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def ratio (w : ℝ) := (w-1)/(w+1)

theorem ratio_bound {w : ℝ} (hw : 0 < w) : |ratio w| < 1 := by
  rw [ratio,abs_div,abs_of_pos (by positivity : 0 < w+1),
    div_lt_iff₀ (by positivity),one_mul,abs_lt]
  constructor <;> linarith

def term (x w : ℝ) (m : ℕ) :=
  (-ratio w)^m * sinc (((m:ℝ)+1)*x) * sinc (((m:ℝ)+2)*x)

def series (x w : ℝ) := ∑' m : ℕ, term x w m

theorem term_bound {x w b : ℝ} (h : |ratio w| ≤ b) (m : ℕ) :
    ‖term x w m‖ ≤ b^m := by
  rw [Real.norm_eq_abs,term,abs_mul,abs_mul,abs_pow,abs_neg]
  calc
    _ ≤ b^m * 1 * 1 := by
      have : 0 ≤ b := (abs_nonneg _).trans h
      gcongr <;> exact abs_sinc_le_one _
    _ = _ := by simp

theorem series_sum (x : ℝ) {w : ℝ} (hw : 0 < w) :
    HasSum (term x w) (series x w) :=
  (Summable.of_norm_bounded
    (summable_geometric_of_lt_one (abs_nonneg _) (ratio_bound hw))
      (term_bound le_rfl)).hasSum

theorem series_limit {α : Type*} {l : Filter α} {x w : α → ℝ} {a b : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hw : Tendsto w l (𝓝 b)) (hb : 0 < b) :
    Tendsto (fun i => series (x i) (w i)) l (𝓝 (series a b)) := by
  obtain ⟨c,hc,ct⟩ := exists_between (ratio_bound hb)
  have r : Tendsto (fun i => ratio (w i)) l (𝓝 (ratio b)) :=
    (hw.sub_const _).div (hw.add_const _) (by positivity)
  refine tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one ((abs_nonneg _).trans hc.le) ct) ?_ ?_
  · intro m
    exact ((r.neg.pow m).mul (continuous_sinc.continuousAt.tendsto.comp
      (hx.const_mul _))).mul (continuous_sinc.continuousAt.tendsto.comp (hx.const_mul _))
  filter_upwards [r.abs.eventually (ge_mem_nhds hc)] with i hi
  exact term_bound hi

theorem series_zero {w : ℝ} (hw : 0 < w) :
    series 0 w = (1+ratio w)⁻¹ := by
  have h := hasSum_geometric_of_abs_lt_one (show |-ratio w| < 1 by
    rw [abs_neg]; exact ratio_bound hw)
  simpa [series,term] using h.tsum_eq

end
end Theory.PlaneWave.Bethe
