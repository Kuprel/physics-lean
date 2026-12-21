import math.EnergyPolar

/-!
# Spatial averaging preserves Laplace positivity

Apply a signed exponential test first. The resulting spatial
kernel is positive on every finite combination and the previous
estimate handles its radial integral.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open WilsonForms LaplaceTests

def Tests (F : ℝ → ℝ → ℝ) :=
  ∀ v, Positive (fun t => pair (spatial (F t)) v v)

variable {F : ℝ → ℝ → ℝ}

theorem Tests.nonneg (p : Tests F) {t : ℝ} (u : 0 < t) :
    ∀ v, 0 ≤ pair (spatial (F t)) v v := fun v => (p v).nonneg _ u

theorem Tests.constant_shift (p : Tests F) {h : ℝ} (u : 0 ≤ h) (b : ℝ)
    (G : ℝ → ℝ → ℝ) (j : ∀ t, 0 < t → ∀ r, F t r = b + G t r) :
    Tests (fun t r => G t r-G (t+h) r) := by
  intro v
  refine ((p v).drop u).congr ?_
  intro t w
  rw [← pair_difference]
  congr 1
  funext x y
  rw [spatial,spatial,spatial,j t w,j (t+h) (add_pos_of_pos_of_nonneg w u),add_sub_add_left_eq_sub]

theorem Tests.probe_positive (p : Tests F) (c : ∀ t, 0 < t → Continuous (F t))
    {a : ℝ} (h : 0 < a) : Positive (fun t => probe a (F t)) := by
  intro ι s t b u j
  let G := fun r => ∑ i ∈ s, b i*F (t i) r
  have k : ∀ v, 0 ≤ pair (spatial G) v v := by
    intro v
    exact (p v s t b u j).trans_eq (pair_test s b (fun i => spatial (F (t i))) v v).symm
  have l : Continuous G := continuous_finsetSum _ fun i e => (c _ (u _ e)).const_mul _
  refine (probe_pos h l k).trans_eq ?_
  simp only [probe,G,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i e =>
    (probe_finite h (c _ (u i e)) (p.nonneg (u i e))).const_mul (b i))]
  simp only [Finset.mul_sum,mul_left_comm (weight a _)]

end
end Theory.RadialEnergy
