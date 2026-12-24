import math.MassiveExpansion
import physics.FrameDetector

namespace Theory.MassiveExpansion
open FiniteGap ActionBasis ActionSeries
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (G : Gap E)

variable (R : Sources ι E)

variable [Fintype ι]

variable {q r : ℝ}

open Charges ChargeTests TransitionMeter ModelOperations FrameDetector

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

theorem effective {m : ℕ} (hm : 0 < m)
    (h₀ : probe D (copies m (family q r)) 0)
    (h₁ : probe D (copies m (family q r)) 1)
    (h : ∀ i, allowed q r (R.vertex i)) : law G R := by
  have result := ActionSeries.leading_gravity_matter_action (action G R) hm
    ((gauss D _ _).mp h₀) ((gauss D _ _).mp h₁) (invariant G R h)
    (fun _ z => z) (fun _ => rfl) (fun w _ => conjugate G R w) (integrable_action G R)
  refine ⟨result.1,fun t ht s hs => ⟨?_,fun y hy => ?_⟩⟩
  · have hz := range ht hs
    have ex (i : ι) := G.eliminate (R.source i) hz
    choose y hy using fun i => (ex i).exists
    exact ⟨y,hy,fun y' hy' => funext fun i => (ex i).unique (hy' i) (hy i)⟩
  · rw [← exact_action G R ht hs y hy]
    exact result.2 t ht s hs

/-- MapID leading-gravity-matter-action. No masses, gap, inverse,
series coefficients, analytic expansion, or infinite family of symmetry checks are supplied. Sources, readouts
and solutions live on the orthogonal complement of the kernel. The terms are labels with complex coefficients. -/
theorem leading_gravity_matter_action (B : E →ₗ[ℝ] E) (hv : Stable B)
    (A : Sources ι (Massive B)) {m : ℕ} (hm : 0 < m)
    (h₀ : probe D (copies m (family q r)) 0)
    (h₁ : probe D (copies m (family q r)) 1)
    (h : ∀ i, allowed q r (A.vertex i)) : law (FiniteGap.sector B hv) A :=
  effective _ _ D hm h₀ h₁ h
end
end Theory.MassiveExpansion
