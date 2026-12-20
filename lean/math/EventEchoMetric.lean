import math.EventEchoEnvelope

/-!
# Two independent metric coefficients

Recover the free radial factor times the peak by continuity at the
inferred radii. Its product with the normalized lapse is the inverse
radial coefficient. Static time has been normalized by making the
angular rate of the photon circle one.
-/
namespace Theory.EventGeometry.Spherical.Radial.Echo
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*}

def scaleAt (P : I → Tables) (r : ℝ) :=
  limUnder (comap (radius P) (𝓝 r)) (fun i => weight (P i))
def radial (P : I → Tables) (r : ℝ) := scaleAt P r * lapse P (r^2)

namespace Survey
variable {G H : Exterior} {U : Factor G} {V : Factor H} {P : I → Tables} (f : Survey P U)
include f

theorem near {r : ℝ} (a : √G.p ≤ r) {s : Set ℝ} (b : s ∈ 𝓝 r) :
    ∃ i, radius P i ∈ s := by
  have z := (sqrt_pos.mpr G.p_pos).trans_le a
  have v := (pow_le_pow_left₀ (sqrt_nonneg G.p) a 2)
  rw [sq_sqrt G.p_pos.le] at v
  have c : Tendsto Real.sqrt (𝓝 (r^2)) (𝓝 (√(r^2))) := continuous_sqrt.tendsto _
  rw [sqrt_sq z.le] at c
  obtain ⟨i,k⟩ := f.sampled v (c b)
  exact ⟨i,by rw [radius,f.locate]; exact k⟩

theorem scale {r : ℝ} (a : √G.p ≤ r) : scaleAt P r = U.D r * G.A G.p := by
  have : (comap (radius P) (𝓝 r)).NeBot := comap_neBot_iff.mpr fun _ b => f.near a b
  have k := ((U.deriv r ((Optics.peak G).trans_le a)).continuousAt.tendsto.comp
    (tendsto_comap (f:=radius P))).mul_const (G.A G.p)
  apply Tendsto.limUnder_eq
  exact k.congr' (Eventually.of_forall fun i => by simp only [Function.comp_apply,f.distance,(f.fits i).scale])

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
      Cap (U.receives (f.flash i).x (U.site (f.flash i) (f.fits i).small).rider) (opening P i) ∧
      ∀ δ ∈ Icc (0:ℝ) (2*π), Spacing (U.against (f.flash i) δ) (short (P i)) :=
  ⟨f.photon,fun _ a => f.metric a,fun i => ⟨f.distance i,f.shadow i,fun _ b => (f.fits i).predict b⟩⟩

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Echo
