import math.BMNSphereExtraction
import math.BMNMatch

/-!
# Matching the first finite-length correction on the two sides
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Filter Topology Sphere

/-- This is an assertion about the two weak coupling coefficients of
actual energy levels. No uniform range of coupling in J is assumed. -/
theorem curvature_match {n : ℕ} (hn : 0 < n) :
    ∃ (A B : ℕ → ℝ) (a b : ℝ),
    (∀ᶠ J in atTop, ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Expansion f (A J) (B J)) ∧
    Expansion (fun g => bulkShift g n) a b ∧
    Tendsto (fun J => (A J,B J)) atTop (𝓝 (a,b)) ∧
    ∀ g : ℝ, 0 ≤ g → ∀ r : ℝ, Response g n r ↔
      Tendsto (fun J : ℕ => J*(g*(A J-a) + g^2*(B J-b))) atTop (𝓝 r) := by
  refine ⟨fun J => firstCoeff J n,fun J => secondCoeff J n,_,_,large_trace hn,
    string_expansion n,particle_limit n,?_⟩
  intro g hg r
  have h : Tendsto (fun J : ℕ => J*(g*(firstCoeff J n - (n:ℝ)^2) +
      g^2*(secondCoeff J n - (-(n:ℝ)^4/4)))) atTop (𝓝 (-2*(g*(n:ℝ)^2))) := by
    convert ((first_rate n).const_mul g).add ((second_cancellation n).const_mul (g^2))
      using 2 <;> ring
  rw [response_iff hg hn]
  exact ⟨fun e => e.symm ▸ h,fun d => tendsto_nhds_unique d h⟩

def stringPolynomial (g : ℝ) (n : ℕ) := g*(n:ℝ)^2-g^2*n^4/4

theorem after_curvature {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n)
    {r : ℝ} (h : Response g n r) :
    Tendsto (fun J : ℕ => (J:ℝ)^2*(quadratic J n g - stringPolynomial g n) - J*r)
      atTop (𝓝 (g*n^2*(3-phaseSize n^2/3) + g^2*n^4*(5/2+phaseSize n^2/6))) := by
  rw [(response_iff hg hn r).mp h]
  convert ((next_first n).const_mul g).add ((second_rate n).const_mul (g^2)) using 2
  · unfold quadratic stringPolynomial
    ring
  · ring

/-- Counterfactual obtained by dropping the contact term from the
second operator. This leaves an error of order 1/J. -/
theorem without_contact (n : ℕ) :
    Tendsto (fun J : ℕ => J*(-firstCoeff J n^2/4+(n:ℝ)^4/4))
      atTop (𝓝 ((n:ℝ)^4)) := by
  convert (((first_rate n).neg.mul ((first_limit n).add_const ((n:ℝ)^2))).div_const 4)
    using 2 <;> ring

theorem contact_matters {n : ℕ} (hn : 0 < n) :
    ¬Tendsto (fun J : ℕ => J*(-firstCoeff J n^2/4+(n:ℝ)^4/4)) atTop (𝓝 0) :=
  fun h => (show (n:ℝ)^4 ≠ 0 by positivity) (tendsto_nhds_unique (without_contact n) h)

end
end Theory.PlaneWave
