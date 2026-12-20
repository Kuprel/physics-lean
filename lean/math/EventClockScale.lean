import math.EventClockBalance

/-!
# Fixing the length scale from finite mass

The ratio of two integrals of observed data tends to the squared
reference radius. The pressure bound controls the error using a
finite mass difference. No mass value or falloff rate is supplied.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*} {G : Exterior} {U : Factor G} {P : I → Snapshot} {t : ℝ}

def FiniteMass (U : Factor G) := ∃ B, ∀ r > √G.p, U.mass r ≤ B
def scaleSq (P : I → Snapshot) := limUnder atTop (fun z => numerator P z / denominator P z)
def radius (P : I → Snapshot) (z : ℝ) := √(scaleSq P) * relative P z

private theorem increases {w v : ℝ → ℝ} (d : ∀ x > 0, HasDerivAt w (v x) x)
    (h : ∀ x > 0, 0 ≤ v x) (p : 1 ≤ t) : w 1 ≤ w t := by
  have m : MonotoneOn w (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun _ a => (d _ a).continuousAt.continuousWithinAt
    · exact fun _ a => (d _ (interior_subset a)).differentiableAt.differentiableWithinAt
    intro x a
    have k : 0 < x := interior_subset a
    rw [(d _ k).deriv]
    exact h _ k
  exact m (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (one_pos.trans_le p)) p

namespace Survey
variable (f : Survey P U) (s : ContinuousOn G.J (Ioi G.p)) (n : U.Dominant)
include f s n

theorem growth (p : 1 ≤ t) :
    (√G.h / G.reference)*(log (G.orbitAt t)-log G.reference) ≤ numerator P t := by
  have k := increases (w:=fun z => numerator P z-(√G.h/G.reference)*log (G.orbitAt z))
    (v:=fun z => high P z-(√G.h/G.reference)*(2*G.speed z)⁻¹)
    (fun _ a => (f.num_rate s a).sub ((G.log_deriv a).const_mul _))
    (fun _ a => sub_nonneg.mpr (f.positive_margin s n a)) p
  rw [(start P).1] at k
  unfold Exterior.reference at k ⊢
  linarith only [k]

theorem unbounded : Tendsto (numerator P) atTop atTop := by
  have a := div_pos (sqrt_pos.mpr G.hh) G.ref_pos
  have l := (tendsto_log_atTop.comp G.unbounded).const_mul_atTop a
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.1 l)
    (b+(√G.h/G.reference)*log G.reference)] with t p u
  simp only [Function.comp_apply] at u
  linarith only [f.growth s n p,u]

theorem error (p : 1 ≤ t) :
    |numerator P t - G.reference^2*denominator P t| ≤
      U.mass (G.orbitAt t)/G.reference - U.mass G.reference/G.reference := by
  let m := fun z => U.mass (G.orbitAt z)/G.reference
  let e := fun z => numerator P z-G.reference^2*denominator P z
  let u := fun z => U.density (G.orbitAt z)*step P z
  let v := fun z => -U.pressure (G.orbitAt z)*step P z
  have de (z : ℝ) (a : 0 < z) : HasDerivAt e (v z) z := by
    unfold v
    rw [← f.pressure_eq s a]
    exact (f.num_rate s a).sub ((f.den_rate s a).const_mul _)
  have w (z : ℝ) (a : 0 < z) : |v z| ≤ u z := by
    unfold v
    rw [abs_mul,abs_neg,abs_of_pos (f.step_pos s a)]
    exact mul_le_mul_of_nonneg_right (n _ ((Optics.peak G).trans (G.beyond_photon a))).2.1
      (f.step_pos s a).le
  have h := increases (w:=m-e) (v:=u-v)
    (fun _ a => (f.mass_rate s a).sub (de _ a))
    (fun z a => sub_nonneg.mpr (abs_le.mp (w z a)).2) p
  have k := increases (w:=m+e) (v:=u+v)
    (fun _ a => (f.mass_rate s a).add (de _ a))
    (fun z a => show 0 ≤ u z + v z by linarith only [(abs_le.mp (w z a)).1]) p
  simp only [m,e,Pi.add_apply,Pi.sub_apply,(start P).1,(start P).2] at h k
  apply abs_le.mpr
  unfold Exterior.reference at h k ⊢
  constructor <;> linarith only [h,k]

theorem scale_limit (b : FiniteMass U) :
    Tendsto (fun z => numerator P z / denominator P z) atTop (𝓝 (G.reference^2)) := by
  obtain ⟨B,q⟩ := b
  let e := fun z => numerator P z-G.reference^2*denominator P z
  have h : ∀ᶠ z in atTop, |e z| ≤ B/G.reference := by
    filter_upwards [eventually_ge_atTop 1] with z a
    have w := G.beyond_photon (one_pos.trans_le a)
    have c : 0 ≤ U.mass G.reference :=
      (sqrt_nonneg _).trans (U.bound n ((Optics.peak G).trans (G.beyond_photon one_pos)))
    exact (f.error s n a).trans ((sub_le_self _ (div_nonneg c G.ref_pos.le)).trans
      (div_le_div_of_nonneg_right (q _ w) G.ref_pos.le))
  have l := f.unbounded s n
  have d := tendsto_bdd_div_atTop_nhds_zero
    (h.mono fun _ k => (abs_le.mp k).1) (h.mono fun _ k => (abs_le.mp k).2) l
  have j := (d.const_sub 1).div_const (G.reference^2)
  rw [sub_zero,one_div] at j
  have v := G.ref_pos
  have a : Tendsto (fun z => denominator P z / numerator P z) atTop (𝓝 ((G.reference^2)⁻¹)) := by
    apply j.congr'
    filter_upwards [l.eventually (eventually_gt_atTop 0)] with z k
    dsimp only [e]
    field_simp
    ring
  simpa only [inv_div,inv_inv] using a.inv₀ (by positivity)

theorem calibration (b : FiniteMass U) : scaleSq P = G.reference^2 :=
  (f.scale_limit s n b).limUnder_eq

theorem distance (b : FiniteMass U) (p : 0 < t) : radius P t = G.orbitAt t := by
  rw [radius,f.calibration s n b,sqrt_sq G.ref_pos.le,f.ratios s p,mul_div_cancel₀ _ G.ref_pos.ne']

theorem locate (b : FiniteMass U) (i : I) : radius P (tag (P i)) = √(f.x i) := by
  rw [f.label,f.distance s n b (G.label_pos (f.outer i)),G.orbit_at (f.outer i)]

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
