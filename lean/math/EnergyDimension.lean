import math.EnergyPrimitive
import math.EnergyBoundary
import math.EnergyMajorant

/-!
# Lowering the dimension of a spatial integral

For each even power the primitive absorbs two powers of the
spatial radius. The power bounds give integrability and justify
both boundary terms.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {F G : ℝ → ℝ} {n k : ℕ} {t s : ℝ}

theorem Decay.spatial (d : Decay (n+2) F) (e : Even n) (p : 0 < t) :
    Integrable (fun r => r^n*F (radius t r)) := by
  have a : Continuous (fun r => F (radius t r)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (d.cont _ (radius_pos p r)).comp (f:=radius t) (radius_diff p r).continuousAt
  obtain ⟨C,h⟩ := d.bound _ p
  refine (cauchy_finite p C).mono' (((continuous_id'.pow n).mul a).aestronglyMeasurable) (ae_of_all _ fun r => ?_)
  have b := d.nonneg _ (radius_pos p r)
  rw [Real.norm_of_nonneg (mul_nonneg (e.pow_nonneg _) b)]
  exact even_bound p le_rfl r e b (h _ (time_le p r))

theorem Decay.radial_zero (d : Decay (n+2) F) (p : 0 < t) :
    Tendsto (fun r => r^(n+1)*F (radius t r)) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := d.bound _ p
  refine tail_zero (n:=n+2) (B:=C) (f:=fun r => F (radius t r))
    (by omega) (fun r _ => d.nonneg _ (radius_pos p r)) ?_
  intro r
  refine le_trans ?_ (h _ (time_le p r))
  refine mul_le_mul_of_nonneg_right ?_ (d.nonneg _ (radius_pos p r))
  exact (le_abs_self _).trans (by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg r) (space_le p r) _)

theorem Decay.radial_diff (d : Decay (n+2+2) F) (p : 0 < t) (r : ℝ) :
    HasDerivAt (fun x => x^(n+1)*primitive F (radius t x))
      (((n:ℝ)+1)*(r^n*primitive F (radius t r)) - r^(n+2)*F (radius t r)) r := by
  have q := radius_pos p r
  have a := (d.diff (by omega) q).comp r (radius_diff p r)
  refine (((hasDerivAt_id' r).pow (n+1)).mul a).congr_deriv ?_
  simp only [Nat.add_sub_cancel,Function.comp_apply,Nat.cast_add,Nat.cast_one,Pi.pow_apply,pow_succ]
  field_simp
  ring

theorem Decay.lower (d : Decay (n+2+2) F) (e : Even n) (p : 0 < t) :
    (∫ r in Ioi (0:ℝ), r^(n+2)*F (radius t r)) =
    ((n:ℝ)+1) * ∫ r in Ioi (0:ℝ), r^n*primitive F (radius t r) := by
  have a := d.down (by omega)
  have i := (a.spatial e p).integrableOn (s:=Ioi 0)
  have j := (d.spatial (e.add even_two) p).integrableOn (s:=Ioi 0)
  have u := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r (_ : r ∈ Ici (0:ℝ)) => d.radial_diff p r)
    ((i.const_mul ((n:ℝ)+1)).sub j) (a.radial_zero p)
  rw [integral_sub (i.const_mul _) j,integral_const_mul,zero_pow (Nat.succ_ne_zero n),
    zero_mul,sub_zero,sub_eq_zero] at u
  exact u.symm

end
end Theory.RadialEnergy
