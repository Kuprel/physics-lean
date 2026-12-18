import math.MaxwellCalculus

/-!
# Constraint propagation and the inhomogeneous field wave equations

The curl evolution conserves the magnetic divergence. With a conserved
source it conserves the difference between charge and electric divergence.
Thus both Gauss laws need only be imposed on one time slice.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential
open scoped ContDiff

variable {E B j : Field} {ρ : Scalar}

theorem electric_rate (h : Equations 1 1 E B j) :
    diff T E = rot B - j := by
  funext i x
  simpa [diff] using h.ampere x i

theorem magnetic_rate (h : Equations 1 1 E B j) :
    diff T B = -rot E := funext fun i => funext fun x => h.faraday x i

theorem diff_add (he : Regular E) (hb : Regular B) (u) :
    diff u (E+B) = diff u E + diff u B :=
  funext fun i => dir_add (he i) (hb i) _
theorem diff_sub (he : Regular E) (hb : Regular B) (u) :
    diff u (E-B) = diff u E - diff u B :=
  funext fun i => dir_sub (he i) (hb i) _
theorem diff_neg (E : Field) (u) : diff u (-E) = -diff u E :=
  funext fun _ => dir_opp _ _

theorem div_rate (h : Equations 1 1 E B j) (hj : Regular j) :
    dir T (div E) = -div j := by
  rw [dir_div h.e,electric_rate h,div_sub (Regular.rot h.b) hj,div_rot h.b,zero_sub]

theorem magnetic_constraint (h : Equations 1 1 E B j) :
    dir T (div B) = 0 := by
  rw [dir_div h.b,magnetic_rate h,div_neg,div_rot h.e,neg_zero]

theorem electric_constraint (h : Equations 1 1 E B j) (hj : Regular j)
    (hr : ContDiff ℝ ∞ ρ) (hc : dir T ρ + div j = 0) :
    dir T (div E - ρ) = 0 := by
  rw [dir_sub (Regular.div h.e) hr,div_rate h hj,eq_neg_of_add_eq_zero_left hc,sub_self]

/-- The initial Gauss constraints and charge conservation are precisely
what the two evolution equations lack. -/
theorem propagate (h : Equations 1 1 E B j) (hj : Regular j)
    (hr : ContDiff ℝ ∞ ρ) (a : ℝ) :
    MaxwellLaws E B j ρ ↔ dir T ρ + div j = 0 ∧
      (∀ y, div E (a,y) = ρ (a,y)) ∧ (∀ y, div B (a,y) = 0) := by
  constructor
  · intro g
    rw [← g.electric_flux,g.magnetic_flux,div_rate h hj]
    simp
  · rintro ⟨hc,he,hb⟩
    refine ⟨h,?_,?_⟩
    · apply sub_eq_zero.mp
      funext x
      exact (constant_time (f := div E - ρ) ((Regular.div h.e).sub hr)
        (electric_constraint h hj hr hc) x.2 x.1 a).trans (sub_eq_zero.mpr (he x.2))
    · funext x
      exact (constant_time (Regular.div h.b) (magnetic_constraint h) x.2 x.1 a).trans (hb _)

/-- In the electric wave equation both polarization current and charge
gradient contribute to the source. -/
theorem electric_wave (h : MaxwellLaws E B j ρ) (hj : Regular j) (i : Fin 3) :
    wave (E i) = -(dir T (j i)) - dir (axis i) ρ := by
  rw [wave_eq]
  change diff T (diff T E) i - lap (E i) = _
  rw [electric_rate h.toEquations, diff_sub (Regular.rot h.b) hj, diff_rot h.b,
    magnetic_rate h.toEquations,rot_neg,Pi.sub_apply,Pi.neg_apply,rot_rot h.e,
    h.electric_flux]
  change -(_ - _) - dir T (j i) - _ = _
  abel

theorem magnetic_wave (h : MaxwellLaws E B j ρ) (hj : Regular j) (i : Fin 3) :
    wave (B i) = rot j i := by
  rw [wave_eq]
  change diff T (diff T B) i - lap (B i) = _
  rw [magnetic_rate h.toEquations,diff_neg,diff_rot h.e,electric_rate h.toEquations,
    rot_sub (Regular.rot h.b) hj, Pi.neg_apply,Pi.sub_apply,rot_rot h.b,h.magnetic_flux,dir_null]
  abel

end
end Theory.Electrodynamics
