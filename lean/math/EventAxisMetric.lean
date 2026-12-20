import math.EventAxisPath

/-!
# Two metric functions from one normal axis and one light flash

The inputs are indexed sequences of probability pairs. The gate
times, radii, emission radius, image sizes, limiting periods and
metric functions are not inputs to the decoder. It presumes ordered
counter-rotating arrivals beginning at the radial front.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

namespace Survey
variable {I : Type*} {G H : Exterior} {U : Factor G} {V : Factor H}
  {P : I → Pairs} (f : Survey P U)
include f

theorem metric {r : ℝ} (a : √G.p ≤ r) :
    lapse P (r^2) = G.F (r^2)/G.A G.p ∧ radial P r = U.D r * G.F (r^2) := by
  have v := (pow_le_pow_left₀ (sqrt_nonneg G.p) a 2)
  rw [sq_sqrt G.p_pos.le] at v
  have l := f.profile v
  refine ⟨l,?_⟩
  rw [radial,f.scale a,l,mul_assoc,mul_div_cancel₀ _ (G.rising _ G.hp.le).ne']

theorem unique (g : Survey P V) :
    G.p = H.p ∧ (∀ i, (f.flash i).o = (g.flash i).o) ∧
    ∀ r ≥ √G.p, G.F (r^2) / G.A G.p = H.F (r^2) / H.A H.p ∧
      U.D r * G.F (r^2) = V.D r * H.F (r^2) := by
  have k := f.photon.symm.trans g.photon
  refine ⟨k,fun i => (f.distance i).symm.trans (g.distance i),fun r a => ?_⟩
  obtain ⟨m,n⟩ := g.metric (show √H.p ≤ r by rwa [← k])
  exact ⟨(f.metric a).1.symm.trans m,(f.metric a).2.symm.trans n⟩

theorem reconstruction :
    edge P = G.p ∧ (∀ r ≥ √G.p,
      lapse P (r^2) = G.F (r^2)/G.A G.p ∧ radial P r = U.D r * G.F (r^2)) ∧
    ∀ i, radius P i = (f.flash i).o ∧
      (∀ n, Normal.duration (P i n) = U.against (f.flash i) (2*π) n) ∧
      Cap (U.receives (f.flash i).x (U.site (f.flash i) (f.fits i).small).rider) (opening P i) ∧
      ∀ δ ∈ Icc (0:ℝ) (2*π), Spacing (U.withMotion (f.flash i) δ) (long (P i)) ∧
        Spacing (U.against (f.flash i) δ) (short (P i)) := by
  refine ⟨f.photon,fun _ a => f.metric a,fun i => ⟨f.distance i,?_,f.shadow i,
    fun _ b => (f.fits i).predict b⟩⟩
  intro n
  simpa only [sub_zero] using ((f.fits i).reads n).2.2

end Survey
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
