import FromAxioms.PencilEnergy
import FromAxioms.HeatEquation

/-!
# The remaining thermodynamic input in Jacobson's argument

Use c = k_B = 1. Heat is the stress flux of the local boost through the
transported area. The physical input is equality with temperature times
the area entropy change to order ε². It suffices to test one boost and
one pencil per nonzero null direction. The limit then holds independently
of the choice, and is equivalent to the null component of the field equation.
-/

namespace FromAxioms.BoostClausius
noncomputable section
open RayTransport RayBundle Rays Horizon Raychaudhuri Matrix Filter Topology
  BoostFlux PencilEnergy
open scoped Real Matrix.Norms.Operator

def defect (g T : Field) (s : Path) (χ : ℝ → Pt) (ℏ G κ ε : ℝ) :=
  (heatIn g T s χ ε - ℏ*κ/(2*π) * (1/(4*ℏ*G) * (1 - area g s (-ε)))) / ε^2

def Balance (g q T : Field) (p : Pt) (ℏ G κ : ℝ) :=
  ∀ k, IsLightRay k → k ≠ 0 → ∃ s χ, Pencil g q p k s ∧ Approximation (vel s) χ κ ∧
    Tendsto (defect g T s χ ℏ G κ) (𝓝[>] 0) (𝓝 0)

variable {g q T : Field} {p k : Pt} {s : Path} {ℏ G κ : ℝ} {χ : ℝ → Pt}
  (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta)
  (hh : ℏ ≠ 0) (hG : G ≠ 0) (hk : κ ≠ 0)

include hg hi hp hh hG hk in
theorem defect_limit (h : Pencil g q p k s) (hb : Approximation (vel s) χ κ) :
    Tendsto (defect g T s χ ℏ G κ) (𝓝[>] 0)
      (𝓝 (κ / (16*π*G) * (8*π*G*quad (atPoint T p) k - quad (ric (LC g q) p) k))) := by
  have l := (heat_limit_at hg hi hp T h hb hk).sub (((area_limit hg hi hp h).const_mul
    (1/(4*ℏ*G))).const_mul (ℏ*κ/(2*π)))
  have he : κ * quad (atPoint T p) k / 2 -
      ℏ*κ/(2*π) * (1/(4*ℏ*G) * (quad (ric (LC g q) p) k / 2)) =
      κ / (16*π*G) * (8*π*G*quad (atPoint T p) k - quad (ric (LC g q) p) k) := by
    have hπ := Real.pi_ne_zero
    field_simp
    ring
  rw [he] at l
  exact l.congr' (Eventually.of_forall fun ε => by unfold defect; ring)

include hg hi hp hh hG hk in
theorem iff_null :
    Balance g q T p ℏ G κ ↔ ∀ k, IsLightRay k →
      quad (ric (LC g q) p) k = 8*π*G * quad (atPoint T p) k := by
  constructor
  · intro law k hn
    by_cases hz : k = 0
    · simp [hz,quad]
    obtain ⟨s,χ,h,hb,hl⟩ := law k hn hz
    have e := tendsto_nhds_unique (defect_limit hg hi hp hh hG hk h hb) hl
    have hnz : κ / (16*π*G) ≠ 0 := by have := Real.pi_ne_zero; positivity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hnz)).symm
  · intro rel k hn hnz
    obtain ⟨s,χ,h,hb,_⟩ := exists_boost hg hi hp T hk hn hnz
    refine ⟨s,χ,h,hb,?_⟩
    simpa only [rel k hn,sub_self,mul_zero] using
      (defect_limit (T := T) hg hi hp hh hG hk h hb)

include hg hi hp hh hG hk in
theorem pointwise (hT : Tᵀ = T) (law : Balance g q T p ℏ G κ) :
    ∃ f : ℝ, ric (LC g q) p + f • eta = (8*π*G) • atPoint T p := by
  obtain ⟨a,ha⟩ := einstein_up_to_metric _ _ (ricci_symmetry hg hi p)
    (RayTransport.symmetric hT p) (8*π*G) ((iff_null hg hi hp hh hG hk).mp law)
  refine ⟨-a,?_⟩
  rw [neg_smul,← ha]
  abel

include hg hi hp hk in
/-- Supply the heat profile to the existing chart theorem, including
the harmless algebraic zero direction where no null frame exists. -/
theorem area_law (law : Balance g q T p ℏ G κ) :
    HeatEquation.AreaLaw (ric (LC g q) p) (atPoint T p) ℏ G κ := by
  intro k hn
  by_cases hz : k = 0
  · subst k
    refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0,
      Eventually.of_forall fun t => ?_, by simp, by simp [deformation],
      by simp [quad],by simp [quad],Eventually.of_forall fun _ => continuousAt_const,?_⟩
    · exact ⟨hasDerivAt_const t _,by simp only [Matrix.zero_mul,neg_zero]; exact hasDerivAt_const t _⟩
    · simp [heat]
  obtain ⟨s,χ,h,hb,hl⟩ := law k hn hz
  obtain ⟨hj,hv,_⟩ := h.initial hp
  refine ⟨J g s,V g s,K g (LC g q) s,flux g T s χ κ,
    h.deviation hg hi hp,by simp [hj],by simp [deformation,hv],h.tidal_trace hg hi hp,
    value hp T h hb hk,PencilEnergy.continuous hg hi hp T h hb,?_⟩
  unfold defect at hl
  simpa only [heatIn,area,flux,hb.heat_eq hk,hj,det_one] using hl

include hg hi hp hh hG hk in
/-- A single successful measurement per direction suffices for all
choices of approximate boost and pencil with the same initial data. -/
theorem independent (law : Balance g q T p ℏ G κ) (hn : IsLightRay k)
    (h : Pencil g q p k s) (hb : Approximation (vel s) χ κ) :
    Tendsto (defect g T s χ ℏ G κ) (𝓝[>] 0) (𝓝 0) := by
  have eq := (iff_null hg hi hp hh hG hk).mp law k hn
  simpa only [eq,sub_self,mul_zero] using (defect_limit (T := T) hg hi hp hh hG hk h hb)

open Curvature
open HeatEquation (AreaLaw inFrame einstein_from_horizons)

/-- A local experiment in an orthonormal chart at one event. Only the
two tensors at that event are compared to the chart-wide fields. -/
def Experiment (R U : Mat) (ℏ G κ : ℝ) :=
  ∃ (b bi S : RayTransport.Field) (x : Pt), bᵀ = b ∧ b * bi = 1 ∧ atPoint b x = eta ∧
    ric (LC b bi) x = R ∧ atPoint S x = U ∧ Balance b bi S x ℏ G κ

theorem Experiment.law {R U : Mat} (h : Experiment R U ℏ G κ) (hk : κ ≠ 0) :
    AreaLaw R U ℏ G κ := by
  obtain ⟨b,bi,S,x,hb,hi,hx,rfl,rfl,hq⟩ := h
  exact area_law hb hi hx hk hq

include hg hi hh hG in
/-- The measured boost version of the chart-wide equation. Stress
conservation gives the same real cosmological constant at every event. -/
theorem einstein (hs : Tᵀ = T)
    (hc : ∀ d, divergence (smoothD 4) (LC g q) q T d = 0)
    (law : ∀ x, ∃ (L D : Mat) (κ : ℝ), L * D = 1 ∧ inFrame L g x = eta ∧ κ ≠ 0 ∧
      Experiment (inFrame L (ricci (smoothD 4) (LC g q)) x) (inFrame L T x) ℏ G κ) :
    ∃ Λ : ℝ, Curvature.einstein (smoothD 4) (LC g q) g q + Λ • g = (8 * π * G) • T := by
  apply einstein_from_horizons g q T hg hi hs hc ℏ G hh hG
  intro x
  obtain ⟨L,D,κ,hD,he,hk,ex⟩ := law x
  exact ⟨L,D,κ,hD,he,hk,Or.inr (ex.law hk)⟩

end
end FromAxioms.BoostClausius
