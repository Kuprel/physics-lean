import math.SourceRecovery
import math.DiskFingerprint
import math.DropletDuality

/-!
# Exact rank recovery from the droplet generating functional

The responses can be compared across different Hilbert spaces. Agreement
near zero along every source fixes the positive integer rank. The converse
uses the finite-rank dictionary.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource Filter Topology

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem weak_rank_iff :
    (∀ J : Current, ∀ᶠ z in 𝓝 (0:ℂ),
      matrixResponse n (scale J z) = particleResponse m (scale J z)) ↔ n = m := by
  constructor
  · intro e
    have h : mean (matrixBulk n) (empty n) = mean (matrixBulk m) (empty m) := by
      apply recover_mean (matrixBulk_cont n) (matrixBulk_cont m) (fixed_empty n) (fixed_empty m)
      intro J
      filter_upwards [e J] with z hz
      rw [← matrix_functional, ← matrix_functional, hz, bulk_response]
    apply profile_rank
    funext p
    apply Complex.ofReal_injective
    rw [← bulk_pair, ← bulk_pair]
    exact congrFun h p
  · rintro rfl J
    exact Eventually.of_forall fun _ => bulk_response _ _

theorem rank_iff : matrixResponse n = particleResponse m ↔ n = m := by
  refine ⟨fun h => weak_rank_iff.mp fun _ => Eventually.of_forall (fun _ => congrFun h _), ?_⟩
  rintro rfl
  exact funext (bulk_response _)

theorem rank_distinction (h : n ≠ m) :
    ∃ J : Current, ∃ᶠ z in 𝓝 (0:ℂ), matrixResponse n (scale J z) ≠ particleResponse m (scale J z) := by
  by_contra! hn
  exact h (weak_rank_iff.mp hn)

end
end Theory.Droplet
