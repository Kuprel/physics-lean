import FromAxioms.PalatiniVariation
import FromAxioms.LightSheets
import FromAxioms.MetricLightSheets

/-!
# From the metric variation to the integrated entropy bound

The general result accepts optical and entropy hypotheses along beams.
For specified smooth geodesics, `integrated_from_generators` constructs
the optical data up to the first caustic or the final cut. In both cases
the source relation follows from the chart and the local action.
-/
namespace FromAxioms.EinsteinSheet
open Matrix Curvature FirstOrderAction PalatiniVariation LightSheets
open Set MeasureTheory Filter Real Raychaudhuri
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {G ℏ : ℝ}

structure Model (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℝ) where
  δ : Fin 4 → Derivation ℝ A A
  g : Mat 4 A
  gi : Mat 4 A
  s : A
  Λ : ℝ
  T : Mat 4 A
  commute : Commuting δ
  symm : gᵀ = g
  inverse : g * gi = 1
  matter : Tᵀ = T
  unit : IsUnit s
  volume : Volume δ (leviCivita δ g gi) s
  action : Stationary δ (leviCivita δ g gi) g gi s (algebraMap ℝ A Λ) (8 * π * G) T

variable (M : Model A G)

theorem field :
    einstein M.δ (leviCivita M.δ M.g M.gi) M.g M.gi + M.Λ • M.g =
      (8 * π * G) • M.T := by
  have h := (equation M.δ _ M.g M.gi M.s M.commute M.symm M.inverse
    (leviCivita_torsion_free _ _ _ M.symm)
    (leviCivita_compatible _ _ _ M.symm M.inverse)
    M.unit M.volume _ _ M.T M.matter).mp M.action
  rwa [show M.Λ • M.g = (algebraMap ℝ A M.Λ) • M.g by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Algebra.smul_def]]

structure Optical (B : Beam) (ℏ L : ℝ) : Prop where
  length : 0 ≤ L
  chart : ∀ x ∈ Icc 0 L, ∃ ev : A →ₐ[ℝ] ℝ,
    M.g.map ev = Horizon.eta ∧
    B.R x = atEvent M.δ (leviCivita M.δ M.g M.gi) M.g ev ∧ B.T x = M.T.map ev
  deviation : ∀ x ∈ Icc 0 L, Deviation B.J B.V B.K x
  regular : ∀ x ∈ Ico 0 L, 0 < B.area x
  twistFree : (deformation B.J B.V 0).IsSymm
  flow : ContinuousOn B.s (Icc 0 L)
  rate : ∀ x ∈ Ioo 0 L, HasDerivAt B.s (B.ds x) x
  gradient : ∀ x ∈ Ioo 0 L, B.ds x ≤ 2 * π / ℏ * B.energy x
  initial : B.s 0 ≤ -expansion B.J B.V 0 / (4 * (G * ℏ))

theorem conditions {B : Beam} {L : ℝ} (h : Optical M B ℏ L) : B.Conditions G ℏ L := by
  refine ⟨⟨h.length,?_,?_,h.deviation,h.regular,h.twistFree,h.flow,h.rate,h.gradient⟩,h.initial⟩
  · intro x hx
    obtain ⟨ev,_,hr,_⟩ := h.chart x hx
    rw [hr]
    exact atEvent_symmetries _ _ _ _ M.commute (leviCivita_torsion_free _ _ _ M.symm)
      M.symm (leviCivita_compatible _ _ _ M.symm M.inverse)
  · intro x hx
    obtain ⟨ev,hf,hr,ht⟩ := h.chart x hx
    rw [hr,ht]
    exact atEvent_einstein _ _ _ _ _ M.inverse hf G M.Λ _ (field M)

theorem integrated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → Beam) (L : X → ℝ) (hg : 0 < G) (hh : 0 < ℏ)
    (H : ∀ᵐ y ∂μ, Optical M (B y) ℏ (L y))
    (hs : Integrable (fun y => (B y).entropy (L y)) μ)
    (ha : Integrable (fun y => (B y).area 0) μ)
    (hb : Integrable (fun y => (B y).area (L y)) μ) :
    (∫ y, (B y).entropy (L y) ∂μ) ≤
      ((∫ y, (B y).area 0 ∂μ) - ∫ y, (B y).area (L y) ∂μ) / (4 * (G * ℏ)) :=
  light_sheet_bound μ B L hg hh (H.mono fun _ h => conditions M h) hs ha hb

/-! ## Specified generators -/

open RayTransport MetricLightSheets Rays

/-- A stationary local metric action and the independent matter conditions.
The stress and its null contraction are measured in the generator's chart. -/
structure StationaryFlux (a : Arc) (m : Matter) (G ℏ c : ℝ) : Prop where
  source : ∃ M : Model (SmoothFn 4) G, M.δ = smoothD 4 ∧ M.g = a.g ∧ M.gi = a.q ∧
    ∀ t ∈ Icc 0 c, m.stress t = atPoint M.T (a.x t)
  flow : ContinuousOn m.flux (Icc 0 c)
  rate : ∀ t ∈ Ioo 0 c, HasDerivAt m.flux (m.rate t) t
  gradient : ∀ t ∈ Ioo 0 c, m.rate t ≤ 2 * π / ℏ * Horizon.quad (m.stress t) (a.v t)
  initial : m.flux 0 ≤ 0

theorem StationaryFlux.laws {a : Arc} {m : Matter} {G ℏ c : ℝ} (h : StationaryFlux a m G ℏ c) :
    Laws a m G ℏ c := by
  refine ⟨?_, h.flow, h.rate, h.gradient⟩
  obtain ⟨M, hd, hg, hq, hT⟩ := h.source
  have he := field M
  rw [hd, hg, hq] at he
  intro t ht
  rw [hT t ht]
  refine ⟨ev (a.x t) ((1 / 2 : ℝ) • scalar (smoothD 4) (LC a.g a.q) a.q) - M.Λ, ?_⟩
  ext i j
  have hentry := congrArg (ev (a.x t)) (congrFun (congrFun he i) j)
  simp only [einstein, ric, LC, atPoint, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, map_add, map_sub, map_mul, map_smul] at hentry ⊢
  linarith

/-- The action-to-entropy theorem on specified smooth arcs, with every
optical input constructed from the metric and the initial null direction. -/
theorem integrated_from_generators {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (a : X → Arc) (m : X → Matter) {G ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (h : ∀ᵐ y ∂μ, StationaryFlux (a y) (m y) G ℏ (a y).solution.stop)
    (hs : Integrable (fun y => ((a y).solution.beam (m y)).entropy (a y).solution.stop) μ)
    (ha : Integrable (fun y => (a y).solution.area (a y).solution.stop) μ) :
    (∫ y, ((a y).solution.beam (m y)).entropy (a y).solution.stop ∂μ) ≤
      (μ.real univ - ∫ y, (a y).solution.area (a y).solution.stop ∂μ) / (4 * (G * ℏ)) :=
  integrated_bound μ a m hg hh (h.mono fun _ hy => ⟨hy.laws, hy.initial⟩) hs ha

end
end FromAxioms.EinsteinSheet
