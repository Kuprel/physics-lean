import FromAxioms.PalatiniVariation
import FromAxioms.LightSheets

/-!
# From the metric variation to the integrated entropy bound

The data along the beam contain only the frame, optical and entropy
hypotheses. Riemann symmetries and the source relation used by the entropy
proof follow from the chart and local action.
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

end
end FromAxioms.EinsteinSheet

