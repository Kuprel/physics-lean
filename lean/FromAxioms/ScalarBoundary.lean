import FromAxioms.HeatBoundary
import FromAxioms.ScalarHamiltonian

/-!
# Time continuation on a total family of interacting scalar states

At imaginary times the matrix elements are correlations of the
ultrafilter limit of the quartic Gibbs tori. Their boundary values
are unitary real-time matrix elements in the same representation.
This one-variable continuation does not assert spacetime locality.
-/
namespace FromAxioms.ScalarBoundary
open ScalarTransfer ScalarHamiltonian ComplexOrbit HeatBoundary
open Filter Topology Complex
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

theorem contraction (s : ℝ) (_ : 0 ≤ s) (x : K A) : ‖(flow A).T s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sqnorm,sqnorm]
  exact add_le_add le_rfl (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (bound A s (R x)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (bound A s (J x)) 2))

def W := value (flow A) (realTime A)

theorem analytic (x y : K A) : DifferentiableOn ℂ (W A x y) HeatBoundary.lower :=
  holomorphic (flow A) (realTime A) (generates A) (contraction A) x y

theorem boundary (x y : K A) (r : ℝ) :
    Tendsto (fun s : ℝ => W A x y (r-s*I)) (𝓝[>] 0) (𝓝 ⟪x,(realTime A).U r y⟫_ℂ) := by
  have a : Tendsto (fun s : ℝ => (r:ℂ)-s*I) (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have h : Continuous (fun s : ℝ => (r:ℂ)-s*I) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have b := ((HeatBoundary.continuous (flow A) (realTime A) x y).tendsto r).comp a
  rw [HeatBoundary.time] at b
  exact b

theorem continuation (x y : words ht) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f HeatBoundary.lower ∧
      (∀ z ∈ HeatBoundary.lower, ‖f z‖ ≤ ‖ket A x s hs‖ * ‖ket A y r hr‖) ∧
      (∀ u : ℝ, 0 ≤ u →
        let v := ForwardShift.rounded ((s+(u+r))/2)
        f (-(u:ℂ)*I) = (PositiveTime.pairing ht x.val (ForwardShift.T ht (v+v) y.val) : ℂ)) ∧
      ∀ a : ℝ, Tendsto (fun b : ℝ => f (a-b*I)) (𝓝[>] 0)
        (𝓝 ⟪ket A x s hs,(realTime A).U a (ket A y r hr)⟫_ℂ) := by
  refine ⟨W A (ket A x s hs) (ket A y r hr),analytic A _ _,
    fun _ h => estimate _ _ (contraction A) _ _ h,fun u hu => ?_,boundary A _ _⟩
  rw [W,imaginary]
  exact euclidean A x y hs hr hu

end
end FromAxioms.ScalarBoundary
