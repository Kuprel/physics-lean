import FromAxioms.Rays
import FromAxioms.LocalBoost

/-!
# Boost energy on the pencil constructed from a smooth metric

Integrate the actual area density times T(χ, k) over the ray. Both
the flux and the area deficit have quadratic leading terms. The inputs
are a smooth stress field, the geometric pencil and the first derivative
of the approximate generator. The resulting heat profile, including its
value at the vertex, is determined by these data.
-/

namespace FromAxioms.PencilEnergy
noncomputable section
open RayTransport RayBundle Rays Horizon Raychaudhuri Matrix Filter Topology BoostFlux

def area (g : Field) (s : Path) (t : ℝ) := (J g s t).det
def stress (T : Field) (s : Path) (t : ℝ) := atPoint T (pos s t)
def flux (g T : Field) (s : Path) (χ : ℝ → Pt) (κ : ℝ) :=
  profile (area g s) (stress T s) (vel s) χ κ
def heatIn (g T : Field) (s : Path) (χ : ℝ → Pt) :=
  energy (area g s) (stress T s) (vel s) χ

variable {g q : Field} {p k : Pt} {s : Path} {κ : ℝ} {χ : ℝ → Pt}
  (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta)
  (T : Field) (h : Pencil g q p k s)

include h in
theorem stress_continuous : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (stress T s) t := by
  filter_upwards [h.motion.position] with t ht
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (RayTransport.along ht (T i j)).continuousAt

include h hg hi hp in
theorem area_continuous : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (area g s) t := by
  filter_upwards [h.deviation hg hi hp] with t ht
  exact (continuous_id.matrix_det.continuousAt).comp (continuousAt_of_hasDerivAt ht.velocity)

include h hp in
theorem value (hb : Approximation (vel s) χ κ) (hk : κ ≠ 0) :
    flux g T s χ κ 0 = quad (atPoint T p) k := by
  obtain ⟨hx,hv,hj,_⟩ := h.start.initial hp
  have ha : area g s 0 = 1 := by simp [area,hj]
  rw [flux,hb.initial hk ha,stress,hx,hv]

include h hg hi hp in
theorem continuous (hb : Approximation (vel s) χ κ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (flux g T s χ κ) t :=
  hb.continuous (area_continuous hg hi hp h) (stress_continuous T h)
    ((h.motion.transport 0).mono fun _ ht => ht.continuousAt)

include h hg hi hp in
theorem heat_limit_at (hb : Approximation (vel s) χ κ) (hk : κ ≠ 0) :
    Tendsto (fun ε => heatIn g T s χ ε / ε^2) (𝓝[>] 0) (𝓝 (κ * quad (atPoint T p) k / 2)) := by
  have l := heat_limit κ _ (continuous hg hi hp T h hb)
  rw [value hp T h hb hk] at l
  exact l.congr' (Eventually.of_forall fun ε => by rw [flux,hb.heat_eq hk];rfl)

include h hg hi hp in
theorem area_limit :
    Tendsto (fun ε => (1 - area g s (-ε)) / ε^2) (𝓝[>] 0)
      (𝓝 (quad (ric (LC g q) p) k / 2)) := by
  obtain ⟨hj,hv,_⟩ := h.initial hp
  have hj' : (J g s 0).det ≠ 0 := by simp [hj]
  have hd : deformation (J g s) (V g s) 0 = 0 := by simp [deformation,hv]
  simpa only [h.tidal_trace hg hi hp,hj,det_one,mul_one,area] using
    true_area_limit _ _ _ (h.deviation hg hi hp) hj' hd

include h hg hi hp in
/-- The error in replacing the actual boosted flux by its tangent
value, including the area evolution, is o(ε²). -/
theorem remainder (hb : Approximation (vel s) χ κ) (hk : κ ≠ 0) :
    Tendsto (fun ε => (heatIn g T s χ ε - κ * quad (atPoint T p) k * ε^2 / 2) / ε^2)
      (𝓝[>] 0) (𝓝 0) := by
  have l := (heat_limit_at hg hi hp T h hb hk).sub
    (tendsto_const_nhds (x := κ * quad (atPoint T p) k / 2))
  rw [sub_self] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ne : 0 < ε := he
  field_simp

include hg hi hp in
/-- Simultaneous shrinking-horizon limits, including existence of a
suitable boost for each nonzero light ray. No heat law is used here. -/
theorem exists_boost (hk : κ ≠ 0) (hn : IsLightRay k) (hnz : k ≠ 0) :
    ∃ s χ, Pencil g q p k s ∧ Approximation (vel s) χ κ ∧
      Tendsto (fun ε => (heatIn g T s χ ε - κ * quad (atPoint T p) k * ε^2 / 2) / ε^2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => (1 - area g s (-ε)) / ε^2) (𝓝[>] 0)
        (𝓝 (quad (ric (LC g q) p) k / 2)) := by
  obtain ⟨s,hs⟩ := exists_pencil g q p hn hnz
  obtain ⟨_,hv,_,_,l,e,hf,_⟩ := hs.start.initial hp
  have hb := LocalBoost.along κ hf hv hs.motion.position
  exact ⟨s,_,hs,hb,remainder hg hi hp T hs hb hk,area_limit hg hi hp hs⟩

end
end FromAxioms.PencilEnergy
