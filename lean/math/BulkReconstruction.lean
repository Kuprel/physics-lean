import math.AsymptoticGap
import math.BulkState

/-!
# What the scalar moment state supplies to a spacetime reconstruction

A packet has a finite expansion in separated products of powers of
nonnegative smearings. The positions and the lattice discretizations
may depend on the time. Only an additive loss in separation is allowed.
The proof derives the exponential estimate and spectral gap from that
geometric condition. Construction of the packet space and identification
of its pairings with these bulk observables remain separate requirements.
-/
namespace Theory.BulkReconstruction
open QuarticLattice SchwingerData SchwingerTime SchwingerSpectrum GramCompletion
open BulkState AsymptoticGap Filter Topology
open BulkCorrelations (Sample Apart)

open scoped InnerProductSpace
noncomputable section

structure Term where
  factor : ℝ
  M : ℝ
  offset : ℝ
  k : ℕ
  l : ℕ
  f : ℝ → ∀ n, Site n → ℝ
  g : ℝ → ∀ n, Site n → ℝ
  left : ∀ s n, Sample M (f s n)
  right : ∀ s n, Sample M (g s n)
  apart : ∀ᶠ s in atTop, ∀ᶠ n in QuarticTori.sizes, Apart (s-offset) (f s n) (g s n)

end
end Theory.BulkReconstruction
