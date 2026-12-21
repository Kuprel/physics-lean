import checks.CheckTraceRadial
import math.TraceGrid

/-!
# Positive energy tests for the spatially separated trace

The finite sums here use the radial function of the selected phase.
Continuum averaging can now be carried out on those sums.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Sparse

theorem distance (u v : Space) (r : ℝ) :
    ‖site v r - site u 0‖ = Real.sqrt (r^2 + ‖v-u‖^2) := by
  have e : ‖site v r - site u 0‖ ^ 2 = r^2 + ‖v-u‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_castSucc,add_comm]
    simp [site,Real.norm_eq_abs]
    change (r - 0)^2 = r^2
    rw [sub_zero]
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr e.symm |>.symm

theorem radial_kernel (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T) {r : ℝ} (p : 0 < r) (u v : Space) :
    kernel P r (site u 0,site v 0) =
      (T.traceTwo (Real.sqrt (r^2 + ‖v-u‖^2))).re := by
  let x := points (site u 0,site v r)
  let y := points (site u 0,site v 0)
  have t (i : Fin 2) : time (x i) = r * stepTime 1 i := by
    fin_cases i
    · change time (site u 0) = r * 0
      rw [site_time,mul_zero]
    change time (site v r) = r * 1
    rw [site_time,mul_one]
  have s : StrictMono (fun i => time (x i)) := by
    simp_rw [t]
    exact fun _ _ q => mul_lt_mul_of_pos_left (steps q) p
  have g : imaginaryTimes x = complexShift r (stepTime 1) y := by
    funext i
    have e : time (y i) = 0 := by
      fin_cases i
      · exact site_time _ _
      exact site_time _ _
    change (time (x i):ℂ) * Complex.I = (time (y i):ℂ) + _
    rw [e,t,Complex.ofReal_zero,zero_add]
  have j : spatialPoints x = spatialPoints y := by
    funext i
    fin_cases i
    · rfl
    change spatial (site v r) = spatial (site v 0)
    rw [site_space,site_space]
  have z := radial h b a W P (strict_separated s)
  rw [show ‖x 1 - x 0‖ = _ from distance u v r,correlation,
    ← (P.source T.selected).euclidean 2 (pairTags T) x s,g,j] at z
  exact z

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem time_positive : LaplaceTests.Positive M.tracePair := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  have q := zero_data M.properties.1 M.refinement.continuum.trace P
  exact LaplaceTests.Positive.congr (q.diagonal 0) fun _ p => (trace_origin M P p).symm

theorem spectral : ∃ ν, LaplaceTests.Represents M.tracePair ν :=
  LaplaceTests.represent (time_positive M)

theorem spatial_positive {ι : Type} (s : Finset ι) (x : ι → Space) :
    LaplaceTests.Positive (fun t => ∑ i ∈ s, ∑ j ∈ s,
      M.tracePair (Real.sqrt (t^2 + ‖x j - x i‖^2))) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  obtain ⟨W⟩ := M.refinement.continuum.ward
  have q := zero_data M.properties.1 M.refinement.continuum.trace P
  apply LaplaceTests.Positive.congr (q.grid s (fun i => site (x i) 0))
  intro r p
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact radial_kernel M.properties.1 M.refinement.continuum.trace
    M.refinement.continuum.fieldSpace W P p (x i) (x j)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.distance
#print axioms WilsonPublicCheck.Trace.radial_kernel
#print axioms WilsonPublicCheck.Trace.time_positive
#print axioms WilsonPublicCheck.Trace.spectral
#print axioms WilsonPublicCheck.Trace.spatial_positive
