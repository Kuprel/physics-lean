import FromAxioms.KillingReadings
import FromAxioms.KruskalMetric
import FromAxioms.HorizonCalibration

/-!
# Normalization and scaling of the two-exterior packet experiment

Use the regular null coordinates on the Kruskal plane. Time translation
is a boost. Its normalization follows from the advanced chart, and the
metric at the bifurcation sphere fixes the leading radial separation.
Only separated real times enter the point-split limit. The complex
profile uses the existing meromorphic convention at the poles.
-/
namespace FromAxioms
noncomputable section
open Filter Topology KruskalRadius KruskalMetric KruskalChart Horizon Unruh
  KillingReadings SourceNode PremiseLinks
open scoped Real ContDiff

namespace KruskalReadings

def boost (x : ℝ) (p : Plane) : Plane := (Real.exp (-x) * p.1,Real.exp x * p.2)

theorem same_radius (R x : ℝ) (p : Plane) : radius R (boost x p) = radius R p := by
  have h : (boost x p).1 * (boost x p).2 = p.1*p.2 := by
    simp only [boost,mul_mul_mul_comm (Real.exp (-x)) p.1,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,one_mul]
  simp only [radius,scale,argument,h]

/-- The advanced coordinate increases by c times the normalized clock
reading. This uses the physical radius and fixes the scale of the boost. -/
theorem normalization {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (t : ℝ) {p : Plane}
    (hp : p.2 ≠ 0) :
    advanced R (boost (surfaceGravity c R * t / c) p) =
      ((advanced R p).1 + c*t,(advanced R p).2) := by
  unfold advanced
  rw [same_radius]
  simp only [boost,Real.log_mul (Real.exp_pos _).ne' hp,Real.log_exp,surfaceGravity_eq c R hR.ne']
  congr 1
  field_simp [hc.ne']
  ring

def radialScale (R : ℝ) := Real.sqrt (factor R 0)

theorem positive {R : ℝ} (hR : 0 < R) : 0 < factor R 0 :=
  (coefficients hR (show (0:Plane) ∈ region by simp [region])).2.2.1

def orbit (R c a κ t : ℝ) :=
  boost (κ*t/c) (-(c^2/a)/radialScale R,c^2/a/radialScale R)

theorem outside {R c a : ℝ} (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (κ t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ε • orbit R c a κ t ∈ region ∧ R < radius R (ε • orbit R c a κ t) := by
  have hn : 0 < radialScale R := Real.sqrt_pos.mpr (positive hR)
  have neg : (ε • orbit R c a κ t).1 * (ε • orbit R c a κ t).2 < 0 := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,orbit,boost]
    apply mul_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg he (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hn))
    · positivity
  have r : ε • orbit R c a κ t ∈ region := neg.trans zero_lt_one
  exact ⟨r,(KruskalRadius.outside hR r).mpr neg⟩

theorem accelerated {a : ℝ} (ha : 0 < a) (R c κ t : ℝ) :
    let τ := (κ/a)*t
    orbit R c a κ t =
      ((c * obsT c a τ - obsX c a τ) / radialScale R,(c * obsT c a τ + obsX c a τ) / radialScale R) := by
  have e : a * (κ/a*t) = κ*t := by field_simp
  simp only [obsT,obsX,e,orbit,boost,Real.sinh_eq,Real.cosh_eq]
  congr 1 <;> ring

def tangent (R c a κ t : ℝ) :=
  KruskalMetric.line R 0 (orbit R c a κ t - orbit R c a κ 0) 0

theorem interval {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (c κ t : ℝ) :
    tangent R c a κ t = Unruh.interval c a (κ/a*t) 0 := by
  have h : (radialScale R)^2 = factor R 0 := Real.sq_sqrt (positive hR).le
  have ne : radialScale R ≠ 0 := (Real.sqrt_pos.mpr (positive hR)).ne'
  simp only [tangent,KruskalMetric.line,accelerated ha,mul_zero,Prod.fst_sub,Prod.snd_sub,
    Unruh.interval]
  rw [← h]
  field_simp
  ring

end KruskalReadings

variable {F Q : Type*} [AddCommGroup F] [Module ℝ F] {D : KillingReadings.Lab F Q}

/-- The support test ties the regular clock to the measured packets.
The two point readings come from the same packet correlation as the
exterior algebra. The smooth coefficients allow a logarithmic term. -/
structure SourceNode.A19.horizonChart (D : KillingReadings.Lab F Q)
    (site : F → Set Plane) (R c a : ℝ) (read : ℝ → ℝ → ℂ) : Prop where
  translate : ∀ t f, site (D.shift t f) = KruskalReadings.boost (-2*π*t) '' site f
  right : ∃ f ∈ D.outside, ∃ x ∈ site f, x.1 < 0 ∧ 0 < x.2
  left : ∃ f, ∃ x ∈ site f, 0 < x.1 ∧ x.2 < 0
  packets : ∀ t : ℝ, t ≠ 0 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ f g : ℕ → D.outside,
    (∀ n, site (f n) ⊆ Metric.closedBall (ε • KruskalReadings.orbit R c a (surfaceGravity c R) 0)
      (1/(n+1:ℝ))) ∧
    (∀ n, site (g n) ⊆ Metric.closedBall (ε • KruskalReadings.orbit R c a (surfaceGravity c R) t)
      (1/(n+1:ℝ))) ∧
    Tendsto (fun n => KillingReadings.entry D (f n) (g n)) atTop (𝓝 (read ε t))
  short : ∀ t : ℝ, t ≠ 0 → ∃ u v h d : ℝ → ℂ,
    ContDiffAt ℝ ∞ u 0 ∧ ContDiffAt ℝ ∞ v 0 ∧ ContDiffAt ℝ ∞ h 0 ∧ ContDiffAt ℝ ∞ d 0 ∧
    u 0 = 1 ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      read ε t = u ε / (4 * (π:ℂ)^2 * ε^2 *
        ((KruskalReadings.tangent R c a (surfaceGravity c R) t : ℂ) + ε * d ε)) +
        Real.log ε * v ε + h ε

namespace KruskalReadings
variable {site : F → Set Plane} {R c a : ℝ} {read : ℝ → ℝ → ℂ}
  (chart : A19.horizonChart D site R c a read)
  (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)

include hR hc in
theorem gravity : 0 < surfaceGravity c R := by rw [surfaceGravity_eq c R hR.ne']; positivity

include chart hR hc in
theorem clock (τ : ℝ) (f : F) :
    site (D.shift (-(τ/(2*π*c/surfaceGravity c R))) f) =
      boost (surfaceGravity c R * τ / c) '' site f := by
  rw [chart.translate]
  have hk := gravity hR hc
  rw [show -2*π* -(τ/(2*π*c/surfaceGravity c R)) = surfaceGravity c R*τ/c by
    field_simp <;> ring]

include chart hR hc ha in
theorem scaling (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ => (ε:ℂ)^2 * read ε t) (𝓝[>] 0)
      (𝓝 (vacuumOnWorldline c a (((surfaceGravity c R / a : ℝ) : ℂ) * t))) := by
  let τ := surfaceGravity c R/a*t
  let s := Unruh.interval c a τ 0
  have hs : s ≠ 0 := (interval_neg c a τ 0 hc.ne' ha.ne'
    (mul_ne_zero (div_ne_zero (gravity hR hc).ne' ha.ne') ht)).ne
  have e : vacuumOnWorldline c a (((surfaceGravity c R / a : ℝ) : ℂ) * t) =
      1 / (4 * (π:ℂ)^2 * s) := by
    simpa [τ,s] using (vacuumOnWorldline_eq_interval c a τ 0).symm
  obtain ⟨u,v,h,d,cu,cv,ch,cd,u0,shape⟩ := chart.short t ht
  have num : ContinuousAt (fun ε : ℝ => (ε:ℂ)) 0 := by fun_prop
  have den : ContinuousAt (fun ε : ℝ => 4 * (π:ℂ)^2 * ((s:ℂ) + ε * d ε)) 0 :=
    continuousAt_const.mul (continuousAt_const.add (num.mul cd.continuousAt))
  have main := cu.continuousAt.div den (by
    simp only [Complex.ofReal_zero,zero_mul,add_zero]
    exact mul_ne_zero (by exact_mod_cast (by positivity : (4:ℝ)*π^2 ≠ 0)) (Complex.ofReal_ne_zero.mpr hs))
  have log : ContinuousAt (fun ε : ℝ => ((ε * Real.log ε : ℝ) : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp Real.continuous_mul_log).continuousAt
  have l := (main.add ((num.mul log).mul cv.continuousAt)).add ((num.pow 2).mul ch.continuousAt)
  rw [e]
  have limit : Tendsto (fun ε : ℝ =>
      u ε / (4*π^2*((s:ℂ)+ε*d ε)) + ε * ((ε * Real.log ε : ℝ) : ℂ) * v ε +
        (ε:ℂ)^2 * h ε) (𝓝[>] 0) (𝓝 ((1:ℂ)/(4*π^2*s))) := by
    simpa [u0] using! (l.continuousWithinAt (s := Set.Ioi 0)).tendsto
  refine limit.congr' ?_
  filter_upwards [shape,self_mem_nhdsWithin] with ε eq he
  have ne : (ε:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < ε from he).ne'
  rw [eq,interval hR ha,Complex.ofReal_mul]
  change _ = (ε:ℂ)^2 * (u ε / (4*π^2*ε^2*((s:ℂ)+ε*d ε)) + _ + _)
  rw [show 4*(π:ℂ)^2*ε^2*((s:ℂ)+ε*d ε) = (4*π^2*((s:ℂ)+ε*d ε)) * (ε:ℂ)^2 by ring,
    ← div_div (u ε) _ ((ε:ℂ)^2), mul_add ((ε:ℂ)^2), mul_add ((ε:ℂ)^2),
    mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
  ring

include chart hR hc ha in
theorem empty_to_fallers :
    ∃ W : ℂ → ℂ, (∀ t : ℝ, t ≠ 0 → Tendsto (fun ε : ℝ => (ε:ℂ)^2 * read ε t)
      (𝓝[>] 0) (𝓝 (W t))) ∧ EmptyToFallers c a (surfaceGravity c R) W ∧
      IsLeast {b : ℝ | 0 < b ∧ ∀ t : ℝ, t ≠ 0 → W (t + b * Complex.I) = W t}
        (2*π*c/surfaceGravity c R) := by
  let W := fun t : ℂ => vacuumOnWorldline c a (((surfaceGravity c R / a : ℝ) : ℂ) * t)
  have e : EmptyToFallers c a (surfaceGravity c R) W := fun _ => rfl
  exact ⟨W,scaling chart hR hc ha,e,HorizonCalibration.period hc ha (gravity hR hc) e⟩

/-- For each separated time, both sequences of packets are in the
exterior algebra. Their centers in regular coordinates are fixed by
the same normalized time used by the thermal flow. -/
def samples (test : A19.horizonPackets D) (V : GaussianReadings.State (covariance test))
    (site : F → Set Plane) (R c a : ℝ) (read : ℝ → ℝ → ℂ) : Prop :=
  ∀ t : ℝ, t ≠ 0 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ f g : ℕ → D.outside,
    (∀ n, site (f n) ⊆ Metric.closedBall (ε • orbit R c a (surfaceGravity c R) 0)
      (1/(n+1:ℝ))) ∧
    (∀ n, site (g n) ⊆ Metric.closedBall (ε • orbit R c a (surfaceGravity c R) t)
      (1/(n+1:ℝ))) ∧
    Tendsto (fun n => KillingReadings.twoPoint test V (f n) (g n)) atTop (𝓝 (read ε t))

include chart in
theorem from_state (test : A19.horizonPackets D)
    (V : GaussianReadings.State (covariance test)) : samples test V site R c a read := by
  intro t ht
  filter_upwards [chart.packets t ht] with ε h
  obtain ⟨f,g,hf,hg,limit⟩ := h
  exact ⟨f,g,hf,hg,by simpa only [KillingReadings.twoPoint_eq] using limit⟩

include chart hR hc ha in
theorem stationary_horizon_correlator (test : A19.horizonPackets D) :
    let β := 2*π*c/surfaceGravity c R
    ∃ v : GaussianReadings.State (covariance test),
      (∀ r, v.W (D.equation r) = 1) ∧
      (∀ f : F, Continuous (fun t : ℝ => inner ℂ v.Ω (v.W (t • f) v.Ω))) ∧
      thermal test v β ∧ samples test v site R c a read ∧
      (∀ t f, site (D.shift (-(t/β)) f) = boost (surfaceGravity c R * t / c) '' site f) ∧
      ∃ W : ℂ → ℂ, (∀ t : ℝ, t ≠ 0 → Tendsto (fun ε : ℝ => (ε:ℂ)^2 * read ε t)
        (𝓝[>] 0) (𝓝 (W t))) ∧ EmptyToFallers c a (surfaceGravity c R) W := by
  have hk := gravity hR hc
  obtain ⟨v,f,r,k⟩ := KillingReadings.state test (show 0 < 2*π*c/surfaceGravity c R by positivity)
  obtain ⟨W,l,e,_⟩ := empty_to_fallers chart hR hc ha
  exact ⟨v,f,r,k,from_state chart test v,clock chart hR hc,W,l,e⟩

theorem hawking {G M ℏ k : ℝ} (hG : 0 < G) (hM : 0 < M) (hk : 0 < k)
    (hc : 0 < c) (ha : 0 < a) (test : A19.horizonPackets D)
    (chart : A19.horizonChart D site (2*G*M/c^2) c a read) :
    let β := 2 * π * c / surfaceGravity c (2*G*M/c^2)
    (∃ v : GaussianReadings.State (covariance test), thermal test v β) ∧
    kmsTemperature ℏ k β = Scales.temperature G ℏ c k M := by
  obtain ⟨v,_,_,kmsLaw,_,_,W,_,e⟩ := stationary_horizon_correlator chart (by positivity) hc ha test
  exact ⟨⟨v,kmsLaw⟩,(hawking_from_state G ℏ c k M a hG hc hk hM ha.ne' W e).2.2⟩

end KruskalReadings
end
end FromAxioms
