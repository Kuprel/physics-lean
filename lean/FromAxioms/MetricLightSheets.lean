import FromAxioms.SheetGeometry
import FromAxioms.AdaptedCurvature
import FromAxioms.FirstCaustic

/-!
# From specified geodesics to the integrated light-sheet bound

Each input arc specifies the central geodesic in a smooth metric chart
orthonormal at the starting event. The local stationary pencil determines
the initial screen. Continue it along the arc and stop at its first
caustic or the requested cut. The field equation and the matter flux laws
are separate inputs, expressed in the original chart.
-/

namespace FromAxioms.MetricLightSheets
noncomputable section

open RayTransport RayBundle Rays Curvature Horizon Raychaudhuri
open LightSheets (Beam FirstCut)
open Set Matrix Filter Topology MeasureTheory

/-- Data specifying one finite generator. No Jacobi field or screen is supplied. -/
structure Arc where
  g : Field
  q : Field
  symmetric : gᵀ = g
  inverse : g * q = 1
  x : ℝ → Pt
  v : ℝ → Pt
  length : ℝ
  generator : Generator (LC g q) x v length
  chart : atPoint g (x 0) = eta
  light : IsLightRay (v 0)
  nonzero : v 0 ≠ 0

structure Extension (a : Arc) where
  path : Path
  start : Starts (a.x 0) (a.v 0) path
  position : pos path = a.x
  velocity : vel path = a.v
  motion : MovesOn a.g a.q (LC a.g a.q) path a.length
  stop : ℝ
  cut : FirstCut (fun t => (J a.g path t).det) a.length stop

theorem Arc.compatible (a : Arc) : Compatible (smoothD 4) (LC a.g a.q) a.g :=
  leviCivita_compatible _ _ _ a.symmetric a.inverse

/-- The extension agrees with the specified local pencil. The interval
of agreement is nontrivial whenever the requested length is positive. -/
theorem Arc.extend (a : Arc) {r : Path}
    (h : Pencil a.g a.q (a.x 0) (a.v 0) r) :
    ∃ e : Extension a, ∃ ε > (0 : ℝ), EqOn e.path r (Icc 0 (min a.length ε)) := by
  obtain ⟨s, h₀, hx, hv, hm, hover⟩ := a.generator.extend h
  have hj := (h₀.initial a.chart).2.2.1
  have hc : ContinuousOn (fun t => (J a.g s t).det) (Icc 0 a.length) := by
    intro t ht
    have hd := hm.deviation a.compatible a.inverse (symmetries a.symmetric a.inverse) h₀ a.chart ht
    exact (LightSheets.area_derivative hd.velocity).continuousAt.continuousWithinAt
  obtain ⟨c, hcut⟩ := LightSheets.exists_firstCut a.generator.length (by simp [hj]) hc
  exact ⟨⟨s, h₀, hx, hv, hm, c, hcut⟩, hover⟩

theorem Arc.exists_extension (a : Arc) : Nonempty (Extension a) := by
  obtain ⟨r, h⟩ := exists_pencil a.g a.q (a.x 0) a.light a.nonzero
  obtain ⟨e, _⟩ := a.extend h
  exact ⟨e⟩

def Arc.solution (a : Arc) : Extension a := Classical.choice a.exists_extension

namespace Extension

variable {a : Arc} (e : Extension a) {t : ℝ}

theorem initial : J a.g e.path 0 = 1 ∧ V a.g e.path 0 = 0 := by
  obtain ⟨_, _, hj, hv, _⟩ := e.start.initial a.chart
  exact ⟨hj, hv⟩

theorem calibrated (ht : t ∈ Icc 0 a.length) :
    Calibrated (atPoint a.g (a.x t)) (e.path t).2.1 := by
  rw [← e.position]
  exact e.motion.calibrated a.compatible e.start a.chart ht

include e in
theorem null_tangent (ht : t ∈ Icc 0 a.length) :
    a.v t ≠ 0 ∧ pair (atPoint a.g (a.x t)) (a.v t) (a.v t) = 0 := by
  rw [← e.velocity]
  refine ⟨?_, e.calibrated ht 0 0⟩
  intro hz
  have h : pair (atPoint a.g (a.x t)) (vel e.path t) (frame e.path 1 t) = -1 :=
    e.calibrated ht 0 1
  simp [hz, pair] at h


/-- All transported vectors have continuous first derivatives, including
at the last cut. The system continues to exist beyond any earlier zero. -/
theorem regularity : ContDiffOn ℝ 1 e.path (Icc 0 a.length) := by
  rcases a.generator.length.eq_or_lt with hl | hl
  · rw [← hl, Icc_self]
    exact (contDiffOn_const (c := e.path 0)).congr (by intro u hu; rw [mem_singleton_iff.mp hu])
  have hu := uniqueDiffOn_Icc hl
  have hd : DifferentiableOn ℝ e.path (Icc 0 a.length) :=
    fun u h => (e.motion u h).differentiableAt.differentiableWithinAt
  refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨hd, ?_⟩
  refine ((RayBundle.regular a.g a.q (LC a.g a.q)).continuous.comp_continuousOn
    hd.continuousOn).congr fun u h => ?_
  exact (e.motion u h).hasDerivWithinAt.derivWithin (hu u h)

theorem deviation (ht : t ∈ Icc 0 a.length) :
    Deviation (J a.g e.path) (V a.g e.path) (K a.g (LC a.g a.q) e.path) t :=
  e.motion.deviation a.compatible a.inverse (symmetries a.symmetric a.inverse) e.start a.chart ht

def area (t : ℝ) := (J a.g e.path t).det

theorem area_initial : e.area 0 = 1 := by simp [area, e.initial.1]

theorem area_derivative (ht : t ∈ Icc 0 a.length) :
    HasDerivAt e.area (LightSheets.areaRate (J a.g e.path t) (V a.g e.path t)) t :=
  LightSheets.area_derivative (e.deviation ht).velocity

theorem area_evolution (ht : t ∈ Ico 0 e.stop) :
    HasDerivAt e.area (expansion (J a.g e.path) (V a.g e.path) t * e.area t) t :=
  area_rate _ _ _ (e.deviation ⟨ht.1, ht.2.le.trans e.cut.mem.2⟩).velocity
    (e.cut.regular t ht).ne'

theorem end_nonneg : 0 ≤ e.area e.stop :=
  e.cut.nonneg (show 0 < e.area 0 by simp [e.area_initial])
    (e.area_derivative e.cut.mem).continuousAt

theorem reaches_end (h : ∀ u ∈ Ico 0 a.length, e.area u ≠ 0) : e.stop = a.length :=
  e.cut.eq_end h


end Extension

/-- Stress in the metric chart and the flux and its derivative along the ray. -/
structure Matter where
  stress : ℝ → Mat
  flux : ℝ → ℝ
  rate : ℝ → ℝ

/-- The remaining field equation and flux assumptions contain no screen variables. -/
structure Laws (a : Arc) (m : Matter) (G ℏ c : ℝ) : Prop where
  einstein : ∀ t ∈ Icc 0 c, ∃ f : ℝ,
    ric (LC a.g a.q) (a.x t) - (8 * Real.pi * G) • m.stress t = f • atPoint a.g (a.x t)
  flow : ContinuousOn m.flux (Icc 0 c)
  derivative : ∀ t ∈ Ioo 0 c, HasDerivAt m.flux (m.rate t) t
  gradient : ∀ t ∈ Ioo 0 c, m.rate t ≤ 2 * Real.pi / ℏ * quad (m.stress t) (a.v t)

namespace Extension

variable {a : Arc} (e : Extension a) {G ℏ : ℝ} {m : Matter}

def beam (m : Matter) : Beam where
  J := J a.g e.path
  V := V a.g e.path
  R := fun t => curvatureComponents (e.path t).2.1 (rm a.g (LC a.g a.q) (a.x t))
  T := fun t => components (e.path t).2.1 (m.stress t)
  s := m.flux
  ds := m.rate

theorem tidal_eq (m : Matter) : (e.beam m).K = K a.g (LC a.g a.q) e.path := by
  funext t
  unfold Beam.K beam K
  rw [adapted_tidal, e.position]
  rfl

theorem energy_eq (m : Matter) (t : ℝ) : (e.beam m).energy t = quad (m.stress t) (a.v t) := by
  rw [Beam.energy, beam, adapted_energy, ← e.velocity]
  rfl

/-- Build every geometric field of the existing evolution theorem. -/
theorem evolution (hm : Laws a m G ℏ e.stop) : (e.beam m).Evolution G ℏ e.stop := by
  have hsub : Icc (0 : ℝ) e.stop ⊆ Icc 0 a.length := Icc_subset_Icc_right e.cut.mem.2
  refine ⟨e.cut.mem.1, ?_, ?_, ?_, e.cut.regular, ?_, hm.flow, hm.derivative, ?_⟩
  · intro t _
    exact curvature_symmetries _ (symmetries a.symmetric a.inverse (a.x t))
  · intro t ht
    obtain ⟨f, hf⟩ := hm.einstein t ht
    exact ⟨f, adapted_einstein (e.calibrated (hsub ht)) a.inverse hf⟩
  · intro t ht
    rw [e.tidal_eq]
    exact e.deviation (hsub ht)
  · simp [deformation, beam, e.initial.2]
  · intro t ht
    rw [e.energy_eq]
    exact hm.gradient t ht

theorem conditions (hm : Laws a m G ℏ e.stop) (hi : m.flux 0 ≤ 0) :
    (e.beam m).Conditions G ℏ e.stop := by
  refine ⟨e.evolution hm, ?_⟩
  simpa [beam, expansion, deformation, e.initial.2] using hi


theorem caustic (hz : e.area e.stop = 0) (hs : ContinuousOn m.flux (Icc 0 e.stop)) :
    Tendsto e.area (𝓝[<] e.stop) (𝓝 0) ∧
    Tendsto (fun t => expansion (J a.g e.path) (V a.g e.path) t * e.area t) (𝓝[<] e.stop)
      (𝓝 (LightSheets.areaRate (J a.g e.path e.stop) (V a.g e.path e.stop))) ∧
    Tendsto (e.beam m).entropy (𝓝[<] e.stop) (𝓝 ((e.beam m).entropy e.stop)) := by
  have hc : 0 < e.stop := e.cut.mem.1.lt_of_ne (by
    intro he
    rw [← he, e.area_initial] at hz
    exact one_ne_zero hz)
  have hsub : Icc (0 : ℝ) e.stop ⊆ Icc 0 a.length := Icc_subset_Icc_right e.cut.mem.2
  obtain ⟨ha, hr⟩ := e.cut.area_limits hc (fun _ ht => e.deviation (hsub ht))
  change Tendsto e.area _ (𝓝 (e.area e.stop)) at ha
  rw [hz] at ha
  exact ⟨ha, hr, Beam.entropy_limit hc hs
    (fun _ ht => (e.area_derivative (hsub ht)).continuousAt.continuousWithinAt)⟩

theorem bound (hG : 0 < G) (hh : 0 < ℏ) (hm : Laws a m G ℏ e.stop) (hi : m.flux 0 ≤ 0) :
    (e.beam m).entropy e.stop ≤ (1 - e.area e.stop) / (4 * (G * ℏ)) := by
  rw [← e.area_initial]
  exact (e.conditions hm hi).bound hG hh

end Extension

/-- The starting area per generator is one. The transverse measure carries
its physical weight. Only the metric arcs and matter are supplied. -/
theorem integrated_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → Arc) (m : X → Matter) {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (hm : ∀ᵐ y ∂μ, Laws (a y) (m y) G ℏ (a y).solution.stop ∧ (m y).flux 0 ≤ 0)
    (hs : Integrable (fun y => ((a y).solution.beam (m y)).entropy (a y).solution.stop) μ)
    (ha : Integrable (fun y => (a y).solution.area (a y).solution.stop) μ) :
    (∫ y, ((a y).solution.beam (m y)).entropy (a y).solution.stop ∂μ) ≤
      (μ.real univ - ∫ y, (a y).solution.area (a y).solution.stop ∂μ) / (4 * (G * ℏ)) := by
  have h₀ : (fun y => ((a y).solution.beam (m y)).area 0) = fun _ => (1 : ℝ) :=
    funext fun y => (a y).solution.area_initial
  have hb := LightSheets.light_sheet_bound μ (fun y => (a y).solution.beam (m y))
    (fun y => (a y).solution.stop) hG hh
    (hm.mono fun y hy => (a y).solution.conditions hy.1 hy.2) hs
    (by rw [h₀]; exact integrable_const _) ha
  rw [h₀, integral_const, smul_eq_mul, mul_one] at hb
  exact hb

end
end FromAxioms.MetricLightSheets
