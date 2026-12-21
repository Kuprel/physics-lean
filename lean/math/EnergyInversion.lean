import math.EnergyScalar
import math.RadialShellFlow

/-!
# Direct inversion of the energy measure

Two time derivatives of radial primitives recover the energy itself.
At each mass the scalar square-root factor becomes the fifth power
of spatial momentum.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}
variable {μ : Measure ℝ} {m : ℝ}

theorem Sixth.scalar_diff (d : Sixth A) (p : 0 < t) :
    HasDerivAt (scalar A) (-(t*primitive A.Y t)/15) t :=
  (d.first.diff (n:=2) (by decide) p).div_const 15

theorem Sixth.first_shell (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    primitive A.Y t = 5*RadialShell.total μ 1 t := by
  have e : scalar A =ᶠ[𝓝 t] RadialShell.total μ 0 := by
    filter_upwards [lt_mem_nhds p] with s q using (RadialShell.total_zero r q).symm
  have a := (d.scalar_diff p).unique ((RadialShell.total_diff r 0 p).congr_of_eventuallyEq e)
  norm_num at a
  field_simp at a
  linarith

theorem Sixth.inversion (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.Y t = RadialShell.total μ 2 t := by
  have e : primitive A.Y =ᶠ[𝓝 t] fun s => 5*RadialShell.total μ 1 s := by
    filter_upwards [lt_mem_nhds p] with s q using d.first_shell r q
  have a := (d.decay.diff (n:=4) (by decide) p).unique
    (((RadialShell.total_diff r 1 p).const_mul 5).congr_of_eventuallyEq e)
  norm_num at a
  field_simp at a
  linarith

theorem Sixth.shell_slope (d : Sixth A) (r : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.X t = t/7 * RadialShell.total μ 3 t := by
  have e : A.Y =ᶠ[𝓝 t] RadialShell.total μ 2 := by
    filter_upwards [lt_mem_nhds p] with s q using d.inversion r q
  have a := (A.dy _ p).unique ((RadialShell.total_diff r 2 p).congr_of_eventuallyEq e)
  norm_num at a
  linarith

end
end Theory.RadialEnergy
