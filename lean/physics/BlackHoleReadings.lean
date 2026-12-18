import math.BlackHoleReadings
import math.PacketContinuity
import physics.ExperimentalConditions
import physics.KillingReadings

namespace Theory
noncomputable section
open Filter Topology ExperimentalConditions SchwarzschildPackets ScalarPatches
open KruskalRadius (region Plane)
open Unruh PremiseLinks GaussianReadings
open scoped Real InnerProductSpace ComplexOrder

/-- Small exterior packets and smooth-remainder integrability follow
from their mathematical support and regularity conditions. -/
theorem ExperimentalConditions.PatchCalibration.scan {R : ℝ} {o : Event} {L : Lens R o}
    {a : Levels} (h : PatchCalibration L a) : ScalarPatches.Scan L a where
  remainder f g hf hg :=
    ⟨remainder_integrable L hf hg,h.regulator f g hf hg,h.residual f g hf hg⟩
  spots p hp ph q hq qh sep n := by
    obtain ⟨m,hf,hg,small⟩ := ((refine_spot R p n).and
      ((refine_spot R q n).and (size_small n))).exists
    obtain ⟨f,g,F,G,e⟩ := h.points p hp ph q hq qh sep m
    exact ⟨f,g,hf f F,hg g G,e.mono fun k hk => hk.trans small⟩

namespace BlackHoleReadings
/-- The same scan is used for the global covariance and for the local
patch comparisons. The laboratory equation handles both null tests. -/
def Probes {R : ℝ} (hR : 0 < R) (m : ℝ) (a : Levels) : Prop :=
  KillingPackets (lab hR m a) ∧ PatchCoverage R a

variable {R m c b : ℝ} {hR : 0 < R} {a : Levels} (test : Probes hR m a)

include test in
theorem packetTest : KillingReadings.Kernel (lab hR m a) :=
  KillingReadings.of_scan test.1

theorem on_sphere (v : GaussianReadings.State (KillingReadings.covariance (packetTest test))) (f g : Test)
    (same : ∀ p ∈ region, ∀ n, sphere n → f (p,n) = g (p,n)) : v.W f = v.W g := by
  let h : NullTest := ⟨f-g,fun p hp n hn => sub_eq_zero.mpr (same p hp n hn)⟩
  have zero : v.W (f-g) = 1 := KillingReadings.free (packetTest test) v (.inr h)
  have eq : KillingReadings.covariance (packetTest test) (f-g) g = 0 := KillingReadings.equation (packetTest test) (.inr h) g
  have e := v.law (f-g) g
  rw [eq,zero,one_mul,sub_add_cancel] at e
  simpa using e.symm

theorem local_form (v : GaussianReadings.State (KillingReadings.covariance (packetTest test))) (o : Event) (ho : physical o) :
    ∃ L : Lens R o, ScalarPatches.regular L (KillingReadings.twoPoint (packetTest test) v) := by
  obtain ⟨L,scan⟩ := test.2 o ho
  refine ⟨L,recover scan.scan ?_⟩
  intro f g
  rw [KillingReadings.twoPoint_eq]
  exact KillingReadings.converges (packetTest test) f g

include test in
theorem chart (hc : 0 < c) (hb : 0 < b) :
    ∃ L : Lens R ScalarScaling.base,
      KruskalReadings.Chart (lab hR m a) site R c b (reading L c b) := by
  obtain ⟨L,scan⟩ := test.2 _ ScalarScaling.physical_base
  have shape : ScalarPatches.regular L (KillingReadings.entry (lab hR m a)) :=
    recover scan.scan (KillingReadings.converges (packetTest test))
  refine ⟨L,SchwarzschildPackets.translate,?_,?_⟩
  · intro t ht
    exact ScalarScaling.samples L _ _ shape (separation hR hc hb t ht)
      (exterior_path hR hc hb 0) (exterior_path hR hc hb t)
  intro t ht
  exact ScalarScaling.shape L _ _ (separation hR hc hb t ht).ne

/-- One vector and one set of operators supply the full-space field
equation, the local smooth remainder on every patch, the exterior
thermal condition, and the scaling limit of the measured two-point
function. The metric and the advanced coordinate fix the clock. -/
structure HartleHawking (test : Probes hR m a) (c b : ℝ)
    (v : GaussianReadings.State (KillingReadings.covariance (packetTest test))) : Prop where
  normalized : ⟪v.Ω,v.Ω⟫_ℂ = 1
  field : ∀ f : Test, v.W (kg hR m f) = 1
  intrinsic : ∀ f g : Test, (∀ p ∈ region, ∀ n, sphere n → f (p,n) = g (p,n)) → v.W f = v.W g
  continuous : ∀ f : Test, Continuous (fun t : ℝ => ⟪v.Ω,v.W (t • f) v.Ω⟫_ℂ)
  strong : ∀ f : Test, ∀ x : v.E, Continuous (fun t : ℝ => v.W (t • f) x)
  localForm : ∀ o, physical o → ∃ L : Lens R o,
    ScalarPatches.regular L (KillingReadings.twoPoint (packetTest test) v)
  stationary : ∀ t, (KillingReadings.flow (packetTest test) v).U t v.Ω = v.Ω
  acts : ∀ t f, KillingReadings.evolve (packetTest test) v t (v.W f) = v.W (shift t f)
  invariant : ∀ t A, A ∈ KillingReadings.algebra (packetTest test) v →
    KillingReadings.evolve (packetTest test) v t A ∈ KillingReadings.algebra (packetTest test) v
  kms : KillingReadings.thermal (packetTest test) v (period R c)
  clock : ∀ t f, site (shift (-(t/period R c)) f) =
    KruskalReadings.boost (surfaceGravity c R * t / c) '' site f
  metric : ∀ t : ℝ, ∀ p : Plane, p ∈ region → p.2 ≠ 0 → ∀ (X : Plane) (s θ φ : ℝ),
    Schwarzschild.form (R/2) (KruskalRadius.radius R p) s
      ![(KruskalChart.velocity R p X).1, (KruskalChart.velocity R p X).2, θ, φ]
      ![(KruskalChart.velocity R p X).1, (KruskalChart.velocity R p X).2, θ, φ] =
    KruskalMetric.line R (boost t p) (boost t X) (θ^2 + s^2 * φ^2)
  advanced : ∀ t : ℝ, ∀ p : Plane, p.2 ≠ 0 →
    KruskalChart.advanced R (KruskalReadings.boost (surfaceGravity c R * t / c) p) =
      ((KruskalChart.advanced R p).1 + c*t,(KruskalChart.advanced R p).2)
  scaling : ∃ (L : Lens R ScalarScaling.base) (W : ℂ → ℂ),
    KruskalReadings.samples (packetTest test) v site R c b (reading L c b) ∧
    (∀ t : ℝ, t ≠ 0 → Tendsto (fun ε : ℝ => (ε:ℂ)^2 * reading L c b ε t)
      (𝓝[>] 0) (𝓝 (W t))) ∧ EmptyToFallers c b (surfaceGravity c R) W ∧
    IsLeast {d : ℝ | 0 < d ∧ ∀ t : ℝ, t ≠ 0 → W (t + d * Complex.I) = W t}
      (period R c)

theorem hartle_hawking (hc : 0 < c) (hb : 0 < b) :
    ∃ v : GaussianReadings.State (KillingReadings.covariance (packetTest test)), HartleHawking test c b v := by
  obtain ⟨L,probe⟩ := chart test hc hb
  obtain ⟨v,free,cont,kms,obs,clock,W,limit,e⟩ :=
    KruskalReadings.stationary_horizon_correlator probe hR hc hb (packetTest test)
  refine ⟨v,KillingReadings.normalized (packetTest test) v,fun f => free (.inl f),
    on_sphere test v,cont,PacketContinuity.strong (packetTest test) v,local_form test v,KillingReadings.fixed (packetTest test) v,
    KillingReadings.geometric (packetTest test) v,
    fun t _ ha => KillingReadings.preserves (packetTest test) v t ha,
    kms,clock,fun t _ hp => measured_metric hR t hp,
    fun t _ hp => KruskalReadings.normalization hR hc t hp,L,W,obs,limit,e,?_⟩
  exact HorizonCalibration.period hc hb (KruskalReadings.gravity hR hc) e

/-- The source experiment fixes a single state. Every comparison
acceleration uses that state and the same normalized exterior clock. -/
theorem common_state (hc : 0 < c) :
    ∃ v : GaussianReadings.State (KillingReadings.covariance (packetTest test)), ∀ b : ℝ, 0 < b → HartleHawking test c b v := by
  obtain ⟨v,h⟩ := hartle_hawking test hc (b := 1) zero_lt_one
  refine ⟨v,fun b hb => ?_⟩
  obtain ⟨L,probe⟩ := chart test hc hb
  obtain ⟨W,limit,e,least⟩ := KruskalReadings.empty_to_fallers probe hR hc hb
  exact ⟨h.normalized,h.field,h.intrinsic,h.continuous,h.strong,h.localForm,h.stationary,
    h.acts,h.invariant,h.kms,h.clock,h.metric,h.advanced,L,W,
    KruskalReadings.from_state probe (packetTest test) v,limit,e,least⟩

/-- The zero covariance and the representation in which all exterior
operators are the identity cannot pass this scaling experiment. -/
theorem detected {v : GaussianReadings.State (KillingReadings.covariance (packetTest test))} (h : HartleHawking test c b v) (hc : 0 < c) (hb : 0 < b) :
    ∃ f g : exterior, KillingReadings.twoPoint (packetTest test) v f g ≠ 0 ∧ v.W g ≠ 1 := by
  have exists_pair : ∃ f g : exterior, KillingReadings.twoPoint (packetTest test) v f g ≠ 0 := by
    by_contra! empty
    obtain ⟨L,W,probe,limit,e,_⟩ := h.scaling
    have vanish : W (1:ℝ) = 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq (limit 1 one_ne_zero) tendsto_const_nhds
      filter_upwards [probe 1 one_ne_zero] with ε obs
      obtain ⟨f,g,_,_,lim⟩ := obs
      have z : reading L c b ε 1 = 0 :=
        tendsto_nhds_unique lim (tendsto_const_nhds.congr'
          (Eventually.of_forall fun n => (empty (f n) (g n)).symm))
      exact show (ε:ℂ)^2 * reading L c b ε 1 = 0 by rw [z,mul_zero]
    let τ := surfaceGravity c R / b
    have tn : τ ≠ 0 := div_ne_zero (KruskalReadings.gravity hR hc).ne' hb.ne'
    have hs := (interval_neg c b τ 0 hc.ne' hb.ne' tn).ne
    have nn : (1 / (4 * π ^ 2 * Unruh.interval c b τ 0) : ℝ) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (by positivity) hs)
    apply Complex.ofReal_ne_zero.mpr nn
    rw [vacuumOnWorldline_eq_interval,sub_zero]
    rw [e,Complex.ofReal_one,mul_one] at vanish
    exact vanish
  obtain ⟨f,g,ne⟩ := exists_pair
  refine ⟨f,g,ne,?_⟩
  intro idle
  have eq : KillingReadings.vector (packetTest test) v g = KillingReadings.vector (packetTest test) v 0 := by
    rw [KillingReadings.vector,KillingReadings.vector,idle,v.unit]
  apply ne
  have e : KillingReadings.twoPoint (packetTest test) v f g = KillingReadings.twoPoint (packetTest test) v f 0 := by
    simp only [KillingReadings.twoPoint,KillingReadings.fringe,eq]
  rw [e,KillingReadings.twoPoint_eq]
  exact (KillingReadings.covariance (packetTest test) f).map_zero

theorem hawking {G M ℏ k : ℝ} (hG : 0 < G) (hM : 0 < M) (hk : 0 < k)
    (hc : 0 < c) (hb : 0 < b) (probe : Probes
      (show 0 < 2*G*M/c^2 by positivity) m a) :
    (∃ v, HartleHawking probe c b v) ∧
    kmsTemperature ℏ k (period (2*G*M/c^2) c) = Scales.temperature G ℏ c k M := by
  obtain ⟨v,all⟩ := common_state probe hc
  have h := all b hb
  obtain ⟨_,W,_,_,e,_⟩ := h.scaling
  exact ⟨⟨v,h⟩,(hawking_from_state G ℏ c k M b hG hc hk hM hb.ne' W e).2.2⟩
end BlackHoleReadings
end
end Theory
