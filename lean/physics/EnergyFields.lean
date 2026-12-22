import physics.EnergyInversion
import math.RadialShellLaplacian

/-!
# The first two radial Laplacians are mass moments

The variables in the Wilson radial equations are fixed by their
derivatives on the open positive axis. This identifies them with
the moments of a single positive measure.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}
variable {μ : Measure ℝ} {m : ℝ}

open RadialShell

theorem Sixth.values (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.Y t = moment μ 0 2 t := by rw [moment_zero,d.inversion r p]

theorem Sixth.slopes (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.X t = RadialShell.slope μ 0 2 t := by
  rw [d.shell_slope r p,RadialShell.slope,moment_zero]
  norm_num

theorem Sixth.laplacian (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.L t = moment μ 2 2 t := by
  have e : A.X =ᶠ[𝓝 t] RadialShell.slope μ 0 2 := by
    filter_upwards [lt_mem_nhds p] with s q using d.slopes r q
  have a := (A.dx _ p).unique ((RadialShell.second r 0 2 p).congr_of_eventuallyEq e)
  rw [d.slopes r p] at a
  norm_num at a
  linarith

theorem Sixth.lap_slope (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.B t = RadialShell.slope μ 2 2 t := by
  have e : A.L =ᶠ[𝓝 t] moment μ 2 2 := by
    filter_upwards [lt_mem_nhds p] with s q using d.laplacian r q
  exact neg_injective ((A.dl _ p).unique ((RadialShell.first r 2 2 p).congr_of_eventuallyEq e))

theorem Sixth.double_lap (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.Z t = moment μ 4 2 t := by
  have e : A.B =ᶠ[𝓝 t] RadialShell.slope μ 2 2 := by
    filter_upwards [lt_mem_nhds p] with s q using d.lap_slope r q
  have a := (A.db _ p).unique ((RadialShell.second r 2 2 p).congr_of_eventuallyEq e)
  rw [d.lap_slope r p] at a
  norm_num at a
  linarith

theorem Sixth.effective (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.localMass t ^ 2 = moment μ 2 2 t / total μ 2 t := by
  rw [← d.inversion r p,← d.laplacian r p]
  exact (eq_div_iff (A.pos _ p).ne').mpr (A.mass_eq p)

end
end Theory.RadialEnergy
