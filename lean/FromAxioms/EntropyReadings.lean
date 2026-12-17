import FromAxioms.AreaCapacity
import FromAxioms.EinsteinSheet
import FromAxioms.SpacelikeProjection
import FromAxioms.PhysicalSources

/-!
# From finite entropy readings to local flux bounds

The two numbers reported by a probe are changes in Shannon entropy
and in the mean of the *same* reference surprisal. The reference
distribution is held fixed for the second measurement. The finite
relative entropy inequality survives positive rescaling and passage
to the limit. This gives both the initial cut and the interior rate.
-/
namespace FromAxioms
noncomputable section
open Set Filter Topology MeasureTheory Real SourceNode Shannon

namespace EntropyReadings

structure Probe where
  n : ℕ
  p : Fin n → ℝ
  q : Fin n → ℝ
  positive : ∀ i, 0 < p i ∧ 0 < q i
  total : ∑ i, p i = 1
  reference : ∑ i, q i = 1

def Probe.change (A : Probe) := shannon 1 A.p - shannon 1 A.q

def Probe.cost (A : Probe) := ∑ i, (A.q i - A.p i) * log (A.q i)

theorem relative (A : Probe) : A.change ≤ A.cost := by
  have one (i : Fin A.n) :
      A.q i * log (A.q i) - A.p i * log (A.p i) ≤
        (A.q i - A.p i) * log (A.q i) + (A.q i - A.p i) := by
    obtain ⟨p,q⟩ := A.positive i
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos q p)) p.le
    rw [Real.log_div q.ne' p.ne',mul_sub,mul_sub,mul_div_cancel₀ _ p.ne'] at h
    linarith
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      A.total,A.reference] at sum
  unfold Probe.change Probe.cost shannon
  linarith

/-- Different resolutions can have different alphabets. The unit
conversion is shared between the two readings at each resolution. -/
def comparison (s k : ℝ) : Prop :=
  ∃ (A : ℕ → Probe) (w : ℕ → ℝ), (∀ n, 0 < w n) ∧
    Tendsto (fun n => w n * (A n).change) atTop (𝓝 s) ∧
    Tendsto (fun n => w n * (A n).cost) atTop (𝓝 k)

theorem bound {s k : ℝ} (lab : comparison s k) : s ≤ k := by
  obtain ⟨A,w,pos,hs,hk⟩ := lab
  exact le_of_tendsto_of_tendsto hs hk
    (Eventually.of_forall fun n => mul_le_mul_of_nonneg_left (relative _) (pos n).le)

/-- Local comparisons on shrinking positive steps. A reference may
depend on the size of the step. -/
def steps (s : ℝ → ℝ) (x k : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 k) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), comparison (s (x+h) - s x) (h * b h)

theorem rate {s : ℝ → ℝ} {x k d : ℝ} (der : HasDerivAt s d x) (lab : steps s x k) :
    d ≤ k := by
  obtain ⟨b,lim,tests⟩ := lab
  apply le_of_tendsto_of_tendsto der.tendsto_slope_zero_right lim
  filter_upwards [tests,self_mem_nhdsWithin] with h test hp
  rw [smul_eq_mul,inv_mul_le_iff₀ (show 0 < h from hp)]
  exact bound test

def profile (s : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℝ → Fin n → ℝ) (gain baseline : ℝ),
    (∀ i, ContDiff ℝ 1 (fun x => p x i)) ∧ (∀ x i, 0 < p x i) ∧
    (∀ x, ∑ i, p x i = 1) ∧ ∀ x, s x = gain * shannon 1 (p x) + baseline

theorem smooth {s : ℝ → ℝ} (cal : profile s) : Differentiable ℝ s := by
  obtain ⟨n,p,g,b,h,hp,_,eq⟩ := cal
  rw [funext eq]
  unfold shannon
  refine (differentiable_const _ |>.mul (differentiable_const _ |>.mul ?_)).add
    (differentiable_const _)
  apply Differentiable.fun_sum
  intro i _
  have di := (h i).differentiable one_ne_zero
  exact di.mul (di.log fun x => (hp x i).ne')

end EntropyReadings
open EntropyReadings

structure SourceNode.A19.fluxTest (s ds e : ℝ → ℝ) (θ G ℏ L : ℝ) : Prop where
  channels : profile s
  rate : ∀ x ∈ Ioo 0 L, ds x = deriv s x
  cut : comparison (s 0) (-θ / (4 * (G * ℏ)))
  thin : ∀ x ∈ Ioo 0 L, steps s x (2 * π / ℏ * e x)

namespace EntropyReadings
variable {s ds e : ℝ → ℝ} {θ G ℏ L : ℝ}

theorem entropy_flux_bounds (lab : A19.fluxTest s ds e θ G ℏ L) :
    Differentiable ℝ s ∧ s 0 ≤ -θ / (4 * (G * ℏ)) ∧
    ∀ x ∈ Ioo 0 L, HasDerivAt s (ds x) x ∧ ds x ≤ 2 * π / ℏ * e x := by
  have h := smooth lab.channels
  refine ⟨h,bound lab.cut, fun x hx => ?_⟩
  rw [lab.rate x hx]
  exact ⟨(h x).hasDerivAt,rate (h x).hasDerivAt (lab.thin x hx)⟩

open EinsteinSheet MetricLightSheets RayTransport Rays Curvature

/-- Keep the metric source equation separate from the flux test.
The canonical transported screen starts with zero expansion. -/
def source (a : Arc) (m : Matter) (G L : ℝ) : Prop :=
  ∃ M : Model (SmoothFn 4) G, M.δ = smoothD 4 ∧ M.g = a.g ∧ M.gi = a.q ∧
    ∀ t ∈ Icc 0 L, m.stress t = atPoint M.T (a.x t)

def arcTest (a : Arc) (m : Matter) (G ℏ L : ℝ) : Prop :=
  A19.fluxTest m.flux m.rate (fun x => Horizon.quad (m.stress x) (a.v x)) 0 G ℏ L

theorem stationary {a : Arc} {m : Matter} (field : source a m G L)
    (lab : arcTest a m G ℏ L) : StationaryFlux a m G ℏ L := by
  obtain ⟨cont,cut,h⟩ := entropy_flux_bounds lab
  exact ⟨field,cont.continuous.continuousOn,fun t ht => (h t ht).1,
    fun t ht => (h t ht).2,by simpa using cut⟩

theorem integrated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (a : X → Arc) (m : X → Matter) (hg : 0 < G) (hh : 0 < ℏ)
    (field : ∀ᵐ y ∂μ, source (a y) (m y) G (a y).solution.stop)
    (lab : ∀ᵐ y ∂μ, arcTest (a y) (m y) G ℏ (a y).solution.stop)
    (hs : Integrable (fun y => ((a y).solution.beam (m y)).entropy (a y).solution.stop) μ)
    (ha : Integrable (fun y => (a y).solution.area (a y).solution.stop) μ) :
    (∫ y, ((a y).solution.beam (m y)).entropy (a y).solution.stop ∂μ) ≤
      (μ.real univ - ∫ y, (a y).solution.area (a y).solution.stop ∂μ) / (4 * (G * ℏ)) :=
  integrated_from_generators μ a m hg hh
    ((field.and lab).mono fun _ h => stationary h.1 h.2) hs ha

open LightSheets Raychaudhuri Horizon Holography

structure OpticsTest (B : Beam) (G L : ℝ) : Prop where
  length : 0 ≤ L
  riemann : ∀ x ∈ Icc 0 L, RiemannSymmetries (B.R x)
  einstein : ∀ x ∈ Icc 0 L, ∃ f : ℝ, contraction (B.R x) - (8 * π * G) • B.T x = f • eta
  deviation : ∀ x ∈ Icc 0 L, Deviation B.J B.V B.K x
  regular : ∀ x ∈ Ico 0 L, 0 < B.area x
  twistFree : (deformation B.J B.V 0).IsSymm

def beamTest (B : Beam) (G ℏ L : ℝ) : Prop :=
  A19.fluxTest B.s B.ds B.energy (expansion B.J B.V 0) G ℏ L

theorem conditions {B : Beam} (geom : OpticsTest B G L)
    (lab : beamTest B G ℏ L) : B.Conditions G ℏ L := by
  obtain ⟨cont,cut,h⟩ := entropy_flux_bounds lab
  exact ⟨⟨geom.length,geom.riemann,geom.einstein,geom.deviation,geom.regular,
    geom.twistFree,cont.continuous.continuousOn,fun t ht => (h t ht).1,
    fun t ht => (h t ht).2⟩,cut⟩

open Spacelike

theorem projection {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Sweep μ) {C : Cones X} {r : X → Set ℝ} (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) (hn : D.NoLeakage)
    (hG : 0 < G) (hh : 0 < ℏ)
    (geom : ∀ᵐ y ∂μ, OpticsTest (D.B y) G (D.L y))
    (lab : ∀ᵐ y ∂μ, beamTest (D.B y) G ℏ (D.L y))
    (hf : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy r ≤ (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) :=
  D.projection hp hr hn hG hh ((geom.and lab).mono fun _ h => conditions h.1 h.2) hf

end EntropyReadings
end
end FromAxioms
