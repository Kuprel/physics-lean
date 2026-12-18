import math.ProductOdds
import math.RegisterRegion
import physics.Axioms
import physics.EntropyAxioms
import physics.SealedReadings
import physics.ShellReadings
import physics.SlabAxioms

/-! # Capture of a complete reconstructed register -/
namespace Theory.TestedCapacity
open ModelOperations QuantumTheory AreaCapacity RegisterRegion Axioms

open MeasureTheory Spacelike LightSheets NullSlabFlux EntropyReadings SealedReadings

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {G ℏ A : ℝ}

/-- Dropping the final area is justified separately on every beam,
including a beam whose final cut is a caustic. -/
theorem sheet {j : X → Current} {B : X → Beam} {L : X → ℝ}
    (lab : ClosedArray j B L) (C : Cones X) {r : X → Set ℝ} {W : ℕ}
    (memory : StorageExperiment (sweep lab) r W) (hG : 0 < G) (hh : 0 < ℏ)
    (geom : ∀ y, OpticsTest (B y) G (L y)) (flux : ∀ y, beamTest (B y) G ℏ (L y)) :
    (W : ℝ) ≤ Real.exp ((sweep lab).boundaryArea / (4 * (G * ℏ))) := by
  have last : 0 ≤ (sweep lab).finalArea :=
    integral_nonneg fun y => final_area_nonneg (B := (B y).withRate) (conditions (geom y) (flux y)) (lab.rays y).length
  apply count_of_entropy_le
  rw [record_entropy memory.messages]
  exact (SealedReadings.area lab C memory hG hh geom flux).trans
    (div_le_div_of_nonneg_right (sub_le_self _ last) (by positivity))

/-- Each positive readable count has a tested sweep of the prescribed
area, or the region as a whole passes the two capture tests. -/
theorem capacity (R : Region) (hG : 0 < G) (hh : 0 < ℏ)
    (route : (∀ W, R.reads W → 0 < W →
      ∃ (j : X → Current) (B : X → Beam) (L : X → ℝ) (lab : ClosedArray j B L)
        (_ : Cones X) (r : X → Set ℝ), StorageExperiment (sweep lab) r W ∧
        (sweep lab).boundaryArea = A ∧ (∀ y, OpticsTest (B y) G (L y)) ∧
        (∀ y, beamTest (B y) G ℏ (L y))) ∨
      (ShellExperiment R G A ∧ CaptureExperiment R G ℏ)) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ Real.exp (A / (4 * (G * ℏ))) := by
  rcases route with sweeps | ⟨lab,test⟩
  · refine finite_capacity R.one fun W read => ?_
    rcases W.eq_zero_or_pos with rfl | pos
    · simpa using (Real.exp_pos _).le
    obtain ⟨j,B,L,lab,C,r,mem,eq,geom,flux⟩ := sweeps W read pos
    rw [← eq]
    exact sheet lab C mem hG hh geom flux
  · exact ShellReadings.capacity hG hh lab test

/-- The closed loading experiment and the independent heat test refer to
the same set of transfers as the code whose size is being bounded. -/
theorem area {N : ℕ} {F : ℕ → StateCount.System} {ops : Family F}
    (r : Reconstructed ops N) (hn : 1 ≤ N) (available : ∀ M : ℝ, Transfer M → Prop)
    (hG : 0 < G) (hh : 0 < ℏ)
    (lab : ShellExperiment (region r hn available) G A)
    (test : CaptureExperiment (region r hn available) G ℏ) :
    Real.log N ≤ A / (4 * (G * ℏ)) := by
  obtain ⟨n,hmax,bound⟩ := ShellReadings.capacity hG hh lab test
  rw [← (RegisterRegion.capacity r hn available).unique hmax] at bound
  exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < N from hn))).2 bound

end Theory.TestedCapacity
