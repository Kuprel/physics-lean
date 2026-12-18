import math.SpinTwoSpectrum
import math.SpinTwoPeriod
import math.SpinTwoShear

/-!
# From the free spectrum to the normalized spacetime action

The spectrum selects the conserved response up to one nonzero scale a.
In the convention δSₘ = ⟨δh,T⟩/2 the gravitational action enters with
a minus sign relative to the generating function of the response.
Writing a = 1/(4κ) identifies the remaining scale with the coupling.
A floor on mode frequencies and a floor on shear energy play distinct
roles. The latter fixes the sign of a.
-/
namespace Theory.SpinTwoDynamics
noncomputable section
open Forces VariationalResponse SpinTwoSpectrum SpinTwoMode

variable {a b c d e : ℝ} {h T : Field} {k : SpinTwoMode.Vec}
    {C : Connection} {S : Action}

/-- Conversion between the response coefficient and the matter coupling. -/
def coupling (a : ℝ) := (4*a)⁻¹

theorem scale (a : ℝ) : (4 * coupling a)⁻¹ = a := by
  simp only [coupling, mul_inv_rev, inv_inv]
  ring
end
end Theory.SpinTwoDynamics

namespace Theory.SpinTwoDynamics
noncomputable section
open Forces VariationalResponse SpinTwoSpectrum SpinTwoMode

variable {a b c d e : ℝ} {h T : Field} {k : SpinTwoMode.Vec}
    {C : Connection} {S : Action}

theorem symbol (hc : Conserves a b c d e) (hs : Stable a b c d e)
    (k : SpinTwoMode.Vec) (h : Field) :
    candidate a b c d e k h = a • candidate 1 (-1) 1 (-1) 1 k h := by
  have hr := (Reciprocity.reciprocal_iff _ _ _ _ _).mp ((stable_iff hc).mp hs).2
  obtain ⟨hb, he, hd⟩ := (conserved_iff a b c d e).mp hc
  rw [he] at hr
  rw [hb, hd, he, hr]
  exact funext fun i => funext fun j => Reciprocity.candidate_scale a k h i j

/-- Every generating action differs from the selected quadratic form by
a field-independent term. Existence follows from `action_of_stable`. -/
theorem unique_action (hc : Conserves a b c d e) (hs : Stable a b c d e)
    (hS : Generates S a b c d e) (k : SpinTwoMode.Vec) (hh : Sym h) :
    S k h - S k 0 = a * FierzPauli.free k h := by
  rw [normalized hS k hh, symbol hc hs, FierzPauli.free, FierzPauli.kernel k hh]
  simp only [Reciprocity.pair, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Matching the physical density is a theorem for the action obtained
from the spectral bound, without an assumed field equation. -/
theorem realize (hc : Conserves a b c d e) (hs : Stable a b c d e)
    (hh : Sym h) (hst : Stationary k h C) (x : SpinTwoMode.Vec) :
    coupled (coupling a) k T h C x =
      -quadratic a b c d e k h + Reciprocity.pair h T / 2 := by
  have hz : quadratic a b c d e k 0 = 0 := by simp [quadratic, Reciprocity.pair]
  have he := unique_action hc hs (action_of_stable hc hs) k hh
  rw [hz, sub_zero] at he
  rw [coupled, reduced hh hst, scale, matter_eq, he]

/-- The static and dynamical tests use the same coefficient. -/
theorem field_equation (hc : Conserves a b c d e) (hs : Stable a b c d e)
    (hh : Sym h) (hT : Sym T) (x : SpinTwoMode.Vec) :
    (∃ C, Extremum (coupling a) k T h C x) ↔
      candidate a b c d e k h = (1/2 : ℝ) • T := by
  have ha := ((stable_iff hc).mp hs).1
  have hκ : coupling a ≠ 0 := by unfold coupling; positivity
  have he : (1/2 : ℝ) • T = a • ((2 * coupling a) • T) := by
    rw [smul_smul, coupling]
    congr 1
    field_simp
    ring
  rw [eliminate hκ hh hT, symbol hc hs, he, smul_right_inj ha]

/-- The time-symbol convention agrees with the actual velocity dependence
after removing the boundary term from the spacetime density. -/
theorem lagrangian_eq (hc : Conserves a b c d e) (hs : Stable a b c d e) :
    lagrangian (quadratic a b c d e) = shearLag (coupling a) := by
  funext v
  rw [shear_value (action_of_stable hc hs), SpinTwoMode.lagrangian_eq,
    div_eq_mul_inv, scale, mul_comm]

theorem energy_eq (hc : Conserves a b c d e) (hs : Stable a b c d e) (v : ℝ) :
    energy (coupling a) v = GravitySign.kinetic a b c d e v := by
  rw [energy, ← lagrangian_eq hc hs]
  exact legendre_energy (action_of_stable hc hs) v

theorem sign (hc : Conserves a b c d e) (hs : Stable a b c d e) :
    (∃ E, PremiseLinks.EnergyFloor (Set.range (energy (coupling a))) E) ↔ 0 < a := by
  rw [funext (energy_eq hc hs), GravitySign.bounded_iff]
  exact ⟨fun hn => lt_of_le_of_ne hn ((stable_iff hc).mp hs).1.symm, le_of_lt⟩
end
end Theory.SpinTwoDynamics
