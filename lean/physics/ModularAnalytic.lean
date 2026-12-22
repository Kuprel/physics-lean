import math.ModularAnalytic
import physics.ImaginaryUnique

/-!
# The analytic generator of the graph powers

An orbit on a spectral packet continues through every bounded strip.
Uniform convergence on the two edges gives the full imaginary-time
relation. Uniqueness also gives the reciprocal group of the commutant.
-/
namespace Theory.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open ImaginaryTime ModularStrip

theorem opposite (ha : Standard M a) (hb : Standard M b) (s : ℝ) :
    (flow M.commutant b a).U s = (flow M a b).U (-s) := by
  have r := implements hb.swap ha.swap
  rw [C_opposite ha] at r
  exact ImaginaryTime.unique r (implements ha hb).backward s

theorem fixed (ha : Standard M a) (t : ℝ) : (flow M a a).U t a = a := by
  have e := (link_iff (b:=a) (x:=a) (y:=a) ha).mp
    ⟨a,by simpa using link a a (M:=M) (B:=1) (one_mem _),
      by simpa using link a a (M:=M.commutant) (B:=1) (one_mem _)⟩
  have h := implements ha ha (a+a)
  rw [e,add_sub_cancel_right] at h
  exact ImaginaryTime.fixed h t

end
end Theory.RelativeGraph.Resolvent
