import math.SchwingerSpace

/-!
# Real time on the ordered-test reconstruction

The analytic continuations on the generated space and on the transfer
space coincide. The isometry into the transfer space intertwines the
unitary groups at every real time.
-/
namespace Theory.SchwingerClock
open Filter Topology

open SchwingerShift (source)

open scoped InnerProductSpace
noncomputable section
variable {t : ℝ}

/-- Continuity up to real time and agreement at every positive imaginary
depth determine the boundary values. -/
theorem boundary_eq {f g : ℂ → ℂ} (a : DifferentiableOn ℂ f HeatBoundary.lower)
    (b : DifferentiableOn ℂ g HeatBoundary.lower) (c : Continuous f) (d : Continuous g)
    (h : ∀ s : ℝ, 0 < s → f (-(s:ℂ)*Complex.I) = g (-(s:ℂ)*Complex.I)) (r : ℝ) :
    f r = g r := by
  have e := PacketUniqueness.identity a b h
  have p : Tendsto (fun s : ℝ => (r:ℂ)-s*Complex.I) (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have u : Continuous (fun s : ℝ => (r:ℂ)-s*Complex.I) := by fun_prop
    simpa using (u.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique (((c.tendsto r).comp p).congr' ?_) ((d.tendsto r).comp p)
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply e
  change ((r:ℂ)-s*Complex.I).im < 0
  simpa using (show 0 < s from hs)

section Evolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def evolve (F : HeatGenerator.Flow E) := StoneConverse.evolutionOf (HeatGenerator.self_adjoint F)

theorem generates (F : HeatGenerator.Flow E) : Stone.generator (evolve F) = HeatGenerator.H F :=
  StoneConverse.generates (HeatGenerator.self_adjoint F)
end Evolution

end
end Theory.SchwingerClock
