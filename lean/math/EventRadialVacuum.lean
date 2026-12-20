import math.EventRadialMass

/-!
# When a mass measurement equals the inner radius

The mass here is twice the usual spherical mass. Saturation says
exactly that the region from the horizon to the measurement is
empty in the sense of the Einstein tensor. It makes no assertion
about the matter farther out.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics

variable {G : Exterior} (U : Factor G) {r : ℝ}

def EmptyTo (r : ℝ) := ∀ y ∈ Ioc (√G.h) r, U.density y = 0

theorem no_stress (n : U.Dominant) (p : √G.h < r) (k : U.density r = 0) :
    U.pressure r = 0 ∧ U.transverse r = 0 ∧ U.E r = 0 := by
  obtain ⟨_,v,w⟩ := n r p
  rw [k,abs_nonpos_iff] at v w
  refine ⟨v,w,?_⟩
  rw [density,v,neg_zero,zero_sub,neg_eq_zero] at k
  exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (lapse_pos p).ne')).resolve_left
    (mul_pos (by norm_num) (radial_pos p)).ne'

theorem equality (n : U.Dominant) (p : √G.h < r) :
    U.mass r = √G.h ↔ U.EmptyTo r := by
  constructor
  · intro e y b
    have w : EqOn (fun _ => √G.h) U.mass (Ioc (√G.h) r) := by
      intro t k
      exact le_antisymm (U.bound n k.1) ((U.mass_increases n k.1 p k.2).trans e.le)
    have v : HasDerivWithinAt (fun _ => √G.h) (U.density y) (Ioc (√G.h) r) y :=
      (U.mass_change b.1).hasDerivWithinAt.congr_of_mem w b
    have q := v.derivWithin (uniqueDiffOn_Ioc _ _ _ b)
    rw [derivWithin_fun_const,Pi.zero_apply] at q
    exact q.symm
  · intro e
    have k : ∀ᶠ y in 𝓝[>] (√G.h), U.mass y = U.mass r := by
      filter_upwards [eventually_mem_nhdsWithin,
        (eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with y h l
      obtain ⟨t,b,g⟩ := exists_hasDerivAt_eq_slope U.mass U.density l
        (fun _ q => (U.mass_change (h.trans_le q.1)).continuousAt.continuousWithinAt)
        (fun _ q => U.mass_change (h.trans q.1))
      rw [e _ ⟨h.trans b.1,b.2.le⟩,eq_div_iff (sub_pos.mpr l).ne',zero_mul] at g
      exact (sub_eq_zero.mp g.symm).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (k.mono fun _ b => b.symm))
      (U.tends_mass n)

theorem interior_vacuum (n : U.Dominant) (e : U.EmptyTo r) {y : ℝ} (p : y ∈ Ioc (√G.h) r) :
    U.D y = U.D r ∧ U.D r * G.F (y^2) = 1-√G.h/y := by
  have t := radial_pos p.1
  have a : U.D y = U.D r := by
    rcases p.2.eq_or_lt with k|k
    · exact congrArg _ k
    obtain ⟨u,b,g⟩ := exists_hasDerivAt_eq_slope U.D (fun x => 2*U.E x) k
      (fun _ q => (U.deriv _ (p.1.trans_le q.1)).continuousAt.continuousWithinAt)
      (fun _ q => U.deriv _ (p.1.trans q.1))
    have h := p.1.trans b.1
    rw [(U.no_stress n h (e _ ⟨h,b.2.le⟩)).2.2,mul_zero,
      eq_div_iff (sub_pos.mpr k).ne',zero_mul] at g
    exact (sub_eq_zero.mp g.symm).symm
  have m := (U.equality n p.1).mpr (fun _ w => e _ ⟨w.1,w.2.trans p.2⟩)
  rw [mass,a] at m
  refine ⟨a,?_⟩
  rw [← m,mul_div_cancel_left₀ _ t.ne',sub_sub_cancel]

end
end Theory.EventGeometry.Spherical.Radial.Factor
