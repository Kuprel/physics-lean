import math.MassIsolation

/-!
# Three successive Laplace readings near a possible atom

Normalize the observations by a candidate mass. When the measure
has no lighter component, the signed difference can stop increasing
at most once. The sign of its second difference is controlled by a
square times a nonnegative multiplier.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

def margin (b : ℝ) (u : ℕ → ℝ) (n : ℕ) := u (n+1) - b*u n
def change (b : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  margin b u (n+1) - margin b u n

theorem weight_next (m x : ℝ) (n : ℕ) :
    weight m (n+1) x = weight m n x * exp (m-x) := by
  rw [weight,weight,← exp_add,Nat.cast_succ]
  congr 1
  ring

def point (m x : ℝ) (n : ℕ) := weight m n x

theorem change_point (m b x : ℝ) (n : ℕ) :
    change b (point m x) n = weight m n x * (exp (m-x) - 1) * (exp (m-x) - b) := by
  simp only [change,margin,point,weight_next]
  ring

theorem change_step {m x : ℝ} (h : m ≤ x) (b : ℝ) (n : ℕ) :
    change b (point m x) (n+1) ≤ b * change b (point m x) n := by
  rw [change_point,change_point,weight_next]
  have v : 0 ≤ 1 - exp (m-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr h))
  have w : 0 < weight m n x := exp_pos _
  linarith only [mul_nonneg (mul_nonneg w.le v) (sq_nonneg (exp (m-x) - b))]

variable {μ : Measure ℝ} (h : regular μ)
include h

theorem margin_integral (m b : ℝ) (n : ℕ) :
    Integrable (fun x => margin b (point m x) n) μ ∧
    (∫ x, margin b (point m x) n ∂μ) = margin b (value μ m) n := by
  have i := h.integrable m (n+1)
  have j := (h.integrable m n).const_mul b
  refine ⟨i.sub j,?_⟩
  unfold margin point value
  rw [integral_sub i j,integral_const_mul]

theorem change_integral (m b : ℝ) (n : ℕ) :
    Integrable (fun x => change b (point m x) n) μ ∧
    (∫ x, change b (point m x) n ∂μ) = change b (value μ m) n := by
  obtain ⟨i,e⟩ := margin_integral h m b (n+1)
  obtain ⟨j,v⟩ := margin_integral h m b n
  refine ⟨i.sub j,?_⟩
  unfold change
  rw [integral_sub i j,e,v]

theorem step_le {m : ℝ} (s : μ (Iio m) = 0) (b : ℝ) (n : ℕ) :
    change b (value μ m) (n+1) ≤ b * change b (value μ m) n := by
  obtain ⟨i,e⟩ := change_integral h m b (n+1)
  obtain ⟨j,v⟩ := change_integral h m b n
  rw [← e,← v,← integral_const_mul]
  exact integral_mono_ae i (j.const_mul b)
    ((supported.mp s).mono fun _ u => change_step u b n)

end
end Theory.MassLaplace
