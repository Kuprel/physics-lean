import math.GasFlux

/-!
# A kinetic gas as the matter source on a light sheet

The geometry and the matter estimates are kept separate. The initial
cut constrains a particle count and an occupation range. In the interior
a bound on cell gradients is needed in addition to the local H theorem.
-/
namespace Theory.GasLightSheet
noncomputable section
open MeasureTheory Set Real BoltzmannCollision BoltzmannCurrent GasFlux
  LightSheets Horizon Raychaudhuri PremiseLinks

variable {P : Type*} [MeasurableSpace P]

def beam (μ : Measure P) (p : P → Four) (F : ℝ → P → ℝ)
    (J V : ℝ → Screen) (R : ℝ → LightSheets.Tensor) : Beam where
  J := J
  V := V
  R := R
  T := fun t => stress μ p (F t)
  s := flux μ p F
  ds := rate μ p F

structure Geometry (B : Beam) (G c : ℝ) : Prop where
  length : 0 ≤ c
  riemann : ∀ t ∈ Icc 0 c, RiemannSymmetries (B.R t)
  einstein : ∀ t ∈ Icc 0 c, ∃ f : ℝ, contraction (B.R t) - (8 * π * G) • B.T t = f • eta
  deviation : ∀ t ∈ Icc 0 c, Deviation B.J B.V B.K t
  regular : ∀ t ∈ Ico 0 c, 0 < B.area t
  twistFree : (deformation B.J B.V 0).IsSymm

structure Controls (μ : Measure P) (p : P → Four) (F : ℝ → P → ℝ)
    (J V : ℝ → Screen) (G ℏ c : ℝ) : Prop where
  regular : ∀ t ∈ Icc 0 c, Regular μ (weight p) F t
  stress : ∀ t ∈ Ioo 0 c, finiteStress μ p (F t)
  variation : ∀ t ∈ Ioo 0 c, slow μ p F ℏ t
  count : Integrable (fun q => weight p q * F 0 q) μ
  cut : ∃ b : ℝ, (∀ᵐ q ∂μ, 0 < F 0 q ∧ -log (F 0 q) ≤ b) ∧
    (1+b) * (∫ q, weight p q * F 0 q ∂μ) ≤ -expansion J V 0 / (4 * (G * ℏ))
end
end Theory.GasLightSheet

namespace Theory.GasLightSheet
noncomputable section
open MeasureTheory Set Real BoltzmannCollision BoltzmannCurrent GasFlux
  LightSheets Horizon Raychaudhuri PremiseLinks

variable {P : Type*} [MeasurableSpace P]

variable {μ : Measure P} {p : P → Four} {F : ℝ → P → ℝ} {J V : ℝ → Screen}
  {R : ℝ → LightSheets.Tensor} {G ℏ c L m : ℝ}

theorem conditions (floor : EnergyFloor (levels p) L) (hs : shell p m)
    (hg : Geometry (beam μ p F J V R) G c) (h : Controls μ p F J V G ℏ c) :
    (beam μ p F J V R).Conditions G ℏ c := by
  refine ⟨⟨hg.length, hg.riemann, hg.einstein, hg.deviation, hg.regular, hg.twistFree,
    ?_, ?_, ?_⟩, ?_⟩
  · exact continuousOn_of_forall_continuousAt fun t ht =>
      (h.regular t ht).differentiate.2.continuousAt
  · exact fun t ht => (h.regular t (Ioo_subset_Icc_self ht)).differentiate.2
  · intro t ht
    exact (le_abs_self _).trans (gradient floor hs (h.regular t (Ioo_subset_Icc_self ht))
      (h.stress t ht) (h.variation t ht)).2
  · obtain ⟨b, hb, hc⟩ := h.cut
    exact initial floor hs (h.regular 0 ⟨le_rfl,hg.length⟩) h.count hb hc

theorem area_bound (floor : EnergyFloor (levels p) L) (hs : shell p m)
    (hg : Geometry (beam μ p F J V R) G c) (h : Controls μ p F J V G ℏ c)
    (hG : 0 < G) (hh : 0 < ℏ) :
    (∫ t in (0 : ℝ)..c, flux μ p F t * (J t).det) ≤
      ((J 0).det - (J c).det) / (4 * (G * ℏ)) :=
  (conditions floor hs hg h).bound hG hh
end
end Theory.GasLightSheet
