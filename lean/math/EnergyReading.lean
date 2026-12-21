import math.EnergyRemove

/-!
# The positive spectral reading of the energy profile

A final integration by parts converts the sixth moment of the
radial slope to the fourth moment of the energy. The constant
is chosen for comparison with the four-dimensional scalar kernel.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

theorem slope_cont (A : Data) (p : 0 < t) : Continuous (slopeAt A t) := by
  have a : Continuous (radius t) := by unfold radius; fun_prop
  have k : Continuous (fun r => A.X (radius t r)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (A.dx _ (radius_pos p r)).continuousAt.comp (f:=radius t) a.continuousAt
  exact k.div a (fun r => (radius_pos p r).ne')

theorem slope_finite (A : Data) (p : 0 < t) :
    Integrable (fun r => r^6*slopeAt A t r) := by
  have k := slope_cont A p
  refine (cauchy_finite p (t^7*A.X t)).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  have b := slope_nonneg A p r
  rw [Real.norm_of_nonneg (by positivity)]
  exact slope_bound A p le_rfl r

theorem fourth_finite (d : Sixth A) (p : 0 < t) :
    Integrable (fun r => r^4*A.field t r) := by
  have k := field_cont A p
  refine (cauchy_finite p (t^6*A.Y t)).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  have b := field_pos A p r
  rw [Real.norm_of_nonneg (by positivity)]
  exact fourth_bound d p r

theorem fourth_identity (d : Sixth A) (p : 0 < t) :
    (∫ r in Ioi (0:ℝ), r^6*slopeAt A t r) =
      5 * ∫ r in Ioi (0:ℝ), r^4*A.field t r := by
  have m (r : ℝ) (_ : r ∈ Ici (0:ℝ)) : HasDerivAt (A.mass t)
      (5*(r^4*A.field t r)-r^6*slopeAt A t r) r := by
    refine (A.mass_diff p r).congr_deriv ?_
    simp only [Data.flux,Data.first,slopeAt]
    ring
  have i := (fourth_finite d p).integrableOn (s:=Ioi 0)
  have j := (slope_finite A p).integrableOn (s:=Ioi 0)
  have u := integral_Ioi_of_hasDerivAt_of_tendsto' m ((i.const_mul 5).sub j) (mass_zero d p)
  rw [integral_sub (i.const_mul 5) j,integral_const_mul,
    show A.mass t 0 = 0 by simp [Data.mass],sub_zero,sub_eq_zero] at u
  exact u.symm

def reading (A : Data) (t : ℝ) :=
  2/(45*π) * (t * ∫ r in Ioi (0:ℝ), r^4*A.field t r)

theorem Admissible.reading_positive (d : Admissible A) :
    LaplaceTests.Positive (reading A) := by
  have q : LaplaceTests.Positive (fun t => t * ∫ r in Ioi (0:ℝ), r^6*slopeAt A t r) := by
    apply LaplaceTests.limit (l:=𝓝[>] (0:ℝ)) (f:=fun h t => (moment6 A h t - moment6 A h (t+h))/h)
    · filter_upwards [eventually_mem_nhdsWithin] with h b
      exact d.positive b b
    exact fun _ p => removal d.power p
  refine (q.scale (by positivity : 0 ≤ 2/(225*π))).congr fun t p => ?_
  rw [fourth_identity d.power p,reading]
  ring

theorem Admissible.measure (d : Admissible A) :
    ∃ μ, LaplaceTests.Represents (reading A) μ := LaplaceTests.represent d.reading_positive

end
end Theory.RadialEnergy
