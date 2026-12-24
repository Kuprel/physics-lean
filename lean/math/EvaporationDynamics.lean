import math.StoneConverse
import math.EvaporationOperators
import math.Curvature

/-!
# Microscopic input and regulated evolution

The Hamiltonians below are in angular-frequency units, so that the
physical energy is ℏ times the generator. The total dynamics include
all inaccessible records. No recovery condition is imposed on the
radiation subsystem, and no late-time map is part of the input.
-/

namespace Theory.EvaporationDynamics
open Stone EvaporationReadout EvaporationRecords EvaporationOperators
open scoped InnerProductSpace
noncomputable section

/-- A positive-energy self-adjoint Hamiltonian, possibly unbounded. -/
structure Hamiltonian (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  frequency : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint frequency
  positive : ∀ x : frequency.domain, 0 ≤ (⟪x.val, frequency x⟫_ℂ).re

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]

namespace Hamiltonian
variable (A : Hamiltonian H) (B : Hamiltonian K)

def flow := StoneConverse.evolutionOf A.selfAdjoint

theorem generator_eq : generator A.flow = A.frequency :=
  StoneConverse.generates A.selfAdjoint

theorem unique (F : Flow H)
    (h : ∀ x : A.frequency.domain,
      HasDerivAt (fun t => F.U t x.val) (-Complex.I • A.frequency x) 0) : F = A.flow :=
  StoneConverse.flow_unique F _ ((Stone.unique F A.selfAdjoint h).symm.trans A.generator_eq.symm)

theorem equation : ∀ x : A.frequency.domain, ∀ t,
    HasDerivAt (fun s => A.flow.U s x.val) (-Complex.I • A.flow.U t (A.frequency x)) t := by
  rw [← A.generator_eq]
  exact Stone.schrodinger A.flow

theorem domain_iff (x : H) :
    x ∈ A.frequency.domain ↔ DifferentiableAt ℝ (fun t => A.flow.U t x) 0 := by
  rw [← A.generator_eq]
  exact Stone.domain_iff A.flow x 0

/-- A graph formulation avoids evaluating an unbounded operator outside
its domain. -/
def Acts (x y : H) : Prop := ∃ h : x ∈ A.frequency.domain, A.frequency ⟨x, h⟩ = y

theorem acts_iff (x y : H) :
    A.Acts x y ↔ HasDerivAt (fun t => A.flow.U t x) (-Complex.I • y) 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    simpa only [A.flow.zero] using A.equation ⟨x,h⟩ 0
  · intro h
    have hd := (A.domain_iff x).mpr h.differentiableAt
    refine ⟨hd, smul_right_injective H (neg_ne_zero.mpr Complex.I_ne_zero) ?_⟩
    have he := A.equation ⟨x,hd⟩ 0
    rw [A.flow.zero] at he
    exact he.unique h

/-- We only assign a physical expectation in statements where the state
is in the domain. -/
def energy (ℏ : ℝ) (x : H) :=
  ℏ * (⟪x, Complex.I • deriv (fun t => A.flow.U t x) 0⟫_ℂ).re

theorem energy_eq (ℏ : ℝ) {x y : H} (h : A.Acts x y) :
    A.energy ℏ x = ℏ * (⟪x,y⟫_ℂ).re := by
  rw [energy, ((A.acts_iff _ _).mp h).deriv, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

/-- The one-sided energy test preserves the full action of the generator
on every vector in its domain, including coherent superpositions. -/
theorem transport (V : H →ₗᵢ[ℂ] K)
    (hv : ∀ t ψ, V (A.flow.U t ψ) = B.flow.U t (V ψ))
    {x y : H} (h : A.Acts x y) : B.Acts (V x) (V y) := by
  rw [B.acts_iff]
  let W := V.toContinuousLinearMap.restrictScalars ℝ
  have ht := W.hasFDerivAt.comp_hasDerivAt 0 ((A.acts_iff x y).mp h)
  change HasDerivAt (fun t => V (A.flow.U t x)) (V (-Complex.I • y)) 0 at ht
  simpa only [hv, map_smul] using ht

theorem preserves_energy (ℏ : ℝ) (V : H →ₗᵢ[ℂ] K)
    (hv : ∀ t ψ, V (A.flow.U t ψ) = B.flow.U t (V ψ))
    {x : H} (hx : x ∈ A.frequency.domain) : B.energy ℏ (V x) = A.energy ℏ x := by
  have h : A.Acts x (A.frequency ⟨x,hx⟩) := ⟨hx, rfl⟩
  rw [A.energy_eq ℏ h, B.energy_eq ℏ (A.transport B V hv h), V.inner_map_map]

theorem translate (B : Hamiltonian K) {x u : K} (h : B.Acts x u) (t : ℝ) :
    B.Acts (B.flow.U t x) (B.flow.U t u) := by
  obtain ⟨hx, rfl⟩ := h
  rw [B.acts_iff]
  have hd := (B.equation ⟨x,hx⟩ (0 + t)).comp_add_const 0 t
  simpa only [zero_add, B.flow.add] using hd

theorem invariant (B : Hamiltonian K) (ℏ t : ℝ) {x : K} (hx : x ∈ B.frequency.domain) :
    B.energy ℏ (B.flow.U t x) = B.energy ℏ x := by
  have h : B.Acts x (B.frequency ⟨x,hx⟩) := ⟨hx,rfl⟩
  rw [B.energy_eq ℏ (translate B h t), B.energy_eq ℏ h, LinearIsometryEquiv.inner_map_map]

theorem nonneg (B : Hamiltonian K) (ℏ : ℝ) (hℏ : 0 ≤ ℏ) {x u : K} (h : B.Acts x u) :
    0 ≤ B.energy ℏ x := by
  rw [B.energy_eq ℏ h]
  obtain ⟨hx, rfl⟩ := h
  exact mul_nonneg hℏ (B.positive ⟨x,hx⟩)

end Hamiltonian

/-- The joint microscopic Hilbert space is written in a fixed readout
basis. The preparation embeds the input at the start of the collapse.
It is fixed before varying time. -/
structure Theory (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  incoming : Hamiltonian H
  outgoing : Hamiltonian K
  total : ∀ n, Hamiltonian (Total K (J n))
  prepare : ∀ n, H →ₗᵢ[ℂ] Total K (J n)
  detector : ∀ n, Detector (J n)

namespace Theory
variable {J : ℕ → Type} [∀ n, Fintype (J n)] (D : Theory H K J)

def history (n : ℕ) (t : ℝ) : H →ₗᵢ[ℂ] Total K (J n) :=
  ((D.total n).flow.U t).toLinearIsometry.comp (D.prepare n)

theorem initial (n : ℕ) (ψ : H) : D.history n 0 ψ = D.prepare n ψ :=
  (D.total n).flow.zero _

theorem schrodinger (n : ℕ) {ψ : H} {v : Total K (J n)}
    (h : (D.total n).Acts (D.prepare n ψ) v) (t : ℝ) :
    HasDerivAt (fun s => D.history n s ψ) (-Complex.I • (D.total n).flow.U t v) t := by
  obtain ⟨hx, rfl⟩ := h
  exact (D.total n).equation ⟨_,hx⟩ t

def emission (z : ℕ × ℝ) : Emission H K (J z.1) :=
  read (D.detector z.1) (D.history z.1 z.2) (D.outgoing.flow.U (-z.2))

theorem probability (n : ℕ) (t : ℝ) (ψ : H) :
    ∑ j, ‖(D.emission (n,t)).op j ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
  (D.emission (n,t)).sum_norm ψ

/-- A bounded observable of the microscopic system in the evolved state. -/
def reading (n : ℕ) (t : ℝ) (ψ : H) (A : Total K (J n) →L[ℂ] Total K (J n)) :=
  ⟪D.history n t ψ, A (D.history n t ψ)⟫_ℂ

/-- Measurements on the outgoing factor in the interaction picture. -/
def outgoingReading (n : ℕ) (t : ℝ) (ψ : H) (A : K →L[ℂ] K) :=
  measure (D.history n t) (D.outgoing.flow.U (-t)) A ψ

theorem outgoing_rank_one (n : ℕ) (t : ℝ) (ψ : H) (x y : K) :
    D.outgoingReading n t ψ (InnerProductSpace.rankOne ℂ y x) =
      (D.emission (n,t)).radiation ψ ψ x y :=
  rank_one (D.detector n) _ _ _ _ _

end Theory
end
end Theory.EvaporationDynamics

/-!
## Geometric tests in the original asymptotic end

Use a smooth four-dimensional chart and the sign convention (−,+,+,+).
The metric has a smooth extension for taking derivatives. Only its values
on the specified regular region are used for matching to gravity. The
existence of a trapped sphere is local and imposes no event horizon at
infinite time. Coordinates at future infinity have u = t − r.
-/

namespace Theory.EvaporationGeometry
open Filter Curvature
open scoped Topology Matrix
noncomputable section

abbrev Axis := Fin 4
abbrev Event := Axis → ℝ
abbrev Spatial := Fin 3 → ℝ
abbrev Field := SmoothFn 4
abbrev Tensor := Matrix Axis Axis Field
abbrev Direction := {v : Spatial // ∑ i, v i ^ 2 = 1}

def components (a : Tensor) (p : Event) : Matrix Axis Axis ℝ := fun i j => (a i j).val p

def pair (a : Tensor) (p x y : Event) := ∑ i, ∑ j, x i * (a i j).val p * y j

def space (x : Event) (i : Fin 3) := x i.succ

def event (t : ℝ) (x : Spatial) : Event := Fin.cons t x

def minkowski (x y : Event) := -x 0 * y 0 + ∑ i, space x i * space y i

def eta (i j : Axis) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

def axis (i : Axis) : Event := Pi.single i 1

/-- The regular region may omit high-curvature events. The arbitrary
extension is used by the smooth-function algebra. -/
structure Chart where
  g : Tensor
  inverse : Tensor
  symmetric : gᵀ = g
  right_inverse : g * inverse = 1
  regular : Set Event
  open_regular : IsOpen regular
  lorentz : ∀ p ∈ regular, ∃ e : Event ≃ₗ[ℝ] Event,
    ∀ x y, pair g p (e x) (e y) = minkowski x y
  time_function : ∀ p ∈ regular, (inverse 0 0).val p < 0

namespace Chart
variable (X : Chart)

def connection := leviCivita (smoothD 4) X.g X.inverse

def einsteinTensor := einstein (smoothD 4) X.connection X.g X.inverse

theorem bianchi (i : Axis) :
    divergence (smoothD 4) X.connection X.inverse X.einsteinTensor i = 0 :=
  smooth_einstein_tensor_conserved X.g X.inverse X.symmetric X.right_inverse i

def wave (f : Field) : Field :=
  ∑ i, ∑ j, X.inverse i j *
    (smoothD 4 i (smoothD 4 j f) - ∑ k, X.connection i k j * smoothD 4 k f)

def volumeFactor (p : Event) := Real.sqrt |(components X.g p).det|

def covariant (v : Axis → Field) (p u : Event) : Event :=
  fun k => ∑ i, u i * ((smoothD 4 i (v k)).val p +
    ∑ j, (X.connection i k j).val p * (v j).val p)

def Future (p v : Event) : Prop := 0 < v 0 ∧ pair X.g p v v ≤ 0

/-- Causality is generated by future-directed differentiable segments
contained in the low-curvature chart. -/
def Segment (x y : Event) : Prop :=
  ∃ γ v : ℝ → Event, γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    γ t ∈ X.regular ∧ HasDerivAt γ (v t) t ∧ X.Future (γ t) (v t)

def Before (x y : Event) : Prop := Relation.ReflTransGen X.Segment x y

def Test (f : Field) : Prop :=
  HasCompactSupport f.val ∧ tsupport f.val ⊆ X.regular

def Spacelike (f g : Field) : Prop :=
  ∀ x ∈ tsupport f.val, ∀ y ∈ tsupport g.val, ¬ X.Before x y ∧ ¬ X.Before y x

/-- All coordinate rotations about the origin act as isometries.
The initial matter is taken in the singlet sector. -/
def Spherical : Prop :=
  ∀ R : Spatial ≃ₗ[ℝ] Spatial, (∀ u v, ∑ i, R u i * R v i = ∑ i, u i * v i) →
    let rotate := fun x : Event => event (x 0) (R (space x))
    ∀ p ∈ X.regular, rotate p ∈ X.regular ∧
      ∀ x y, pair X.g (rotate p) (rotate x) (rotate y) = pair X.g p x y

def Tangent (v : Direction) (x : Event) : Prop :=
  x 0 = 0 ∧ ∑ i, v.val i * space x i = 0

def Normal (v : Direction) (p n : Event) : Prop :=
  0 < n 0 ∧ pair X.g p n n = 0 ∧ ∀ x, Tangent v x → pair X.g p x n = 0

def TwoFrame (v : Direction) (p x y : Event) : Prop :=
  Tangent v x ∧ Tangent v y ∧ pair X.g p x x = 1 ∧ pair X.g p y y = 1 ∧ pair X.g p x y = 0

def expansion (n : Axis → Field) (p x y : Event) :=
  pair X.g p (X.covariant n p x) x + pair X.g p (X.covariant n p y) y

/-- Both future null expansions are strictly negative on a whole
closed spacelike sphere. The two normals cannot be the same ray. -/
def Trapped (t r : ℝ) : Prop :=
  0 < r ∧ ∃ a b : Axis → Field, ∀ v : Direction,
    let p := event t (r • v.val)
    let n := fun i => (a i).val p
    let m := fun i => (b i).val p
    p ∈ X.regular ∧ X.Normal v p n ∧ X.Normal v p m ∧ pair X.g p n m = -2 ∧
    (∃ x y, X.TwoFrame v p x y) ∧ ∀ x y, X.TwoFrame v p x y →
      X.expansion a p x y < 0 ∧ X.expansion b p x y < 0

def outgoing (u r : ℝ) (v : Direction) := event (u + r) (r • v.val)
def incoming (v r : ℝ) (d : Direction) := event (v - r) (r • d.val)

/-- Uniform inverse-radius falloff along each asymptotic cut.
Both the advanced and retarded ends use the same spatial directions. -/
def FlatAlong (line : ℝ → Direction → Event) : Prop :=
  ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ v, line r v ∈ X.regular ∧
    ∀ i j, r * |(X.g i j).val (line r v) - eta i j| ≤ C

def AsymptoticallyFlat : Prop :=
  (∀ u, X.FlatAlong (outgoing u)) ∧ (∀ v, X.FlatAlong (incoming v)) ∧
  (∀ t, X.FlatAlong (fun r v => event t (r • v.val)))

/-- Round Bondi gauge in the far zone. At fixed retarded time the
radial derivative is (1,d). The tangential vectors below have unit
coordinate radius, accounting for the r² in the angular metric. -/
def BondiGauge (u : ℝ) : Prop :=
  ∀ᶠ r : ℝ in atTop, ∀ d : Direction,
    let p := outgoing u r d
    let k := event 1 d.val
    p ∈ X.regular ∧ pair X.g p k k = 0 ∧
    (∀ x, Tangent d x → pair X.g p k x = 0) ∧
    ∀ x y, Tangent d x → Tangent d y → pair X.g p x y = minkowski x y

def Bondi (G u m : ℝ) : Prop :=
  X.BondiGauge u ∧ ∀ d, Tendsto (fun r => r * ((X.g 0 0).val (outgoing u r d) + 1))
    atTop (𝓝 (2 * G * m))

theorem bondi_unique {G u m m' : ℝ} (hg : 0 < G) (h : X.Bondi G u m) (h' : X.Bondi G u m') :
    m = m' := by
  let d : Direction := ⟨![1,0,0], by simp [Fin.sum_univ_succ]⟩
  exact mul_left_cancel₀ (mul_pos (by norm_num) hg).ne' (tendsto_nhds_unique (h.2 d) (h'.2 d))

/-- In the Cartesian chart t = u + r the outgoing Schwarzschild metric
is η + (2 GM/r) du². Compare the exterior on a slowly evolving cut. -/
def StaticError (G u m ε : ℝ) : Prop :=
  ∀ r : ℝ, 2 * G * m < r → ∀ d : Direction,
    let p := outgoing u r d
    let du := event 1 (-d.val)
    p ∈ X.regular ∧ ∀ i j,
      |(X.g i j).val p - (eta i j + 2 * G * m / r * du i * du j)| ≤ ε

/-- No incoming stress flux from past null infinity after the finite
incoming pulse. -/
def Isolated (T : Tensor) (cut : ℝ) : Prop :=
  ∀ v > cut, ∀ d, Tendsto (fun r => r ^ 2 * (T 0 0).val (incoming v r d)) atTop (𝓝 0)

def Forms (G mass start : ℝ) : Prop :=
  (∀ r, ¬ X.Trapped 0 r) ∧
  ∃ t r, 0 < t ∧ t < start ∧ G * mass ≤ r ∧ r < 2 * G * mass ∧ X.Trapped t r

end Chart
end
end Theory.EvaporationGeometry

/-!
## An operational low-energy matter sector

The same fixed probes are used on every collapse state. In a regular
chart the scalar field is tested in Weyl form, with phases computed from
retarded and advanced solutions of the massless wave equation. Test the
relations on every state reached by a few weak field operators, with one
bound on their total strength and one time window. The stress probe must
also give the scalar stress response to coherent displacements. All limits
here are at fixed physical coordinates.
-/

namespace Theory.EvaporationField
open Filter Curvature EvaporationGeometry EvaporationDynamics EvaporationReadout
open scoped Topology InnerProductSpace Matrix
noncomputable section

structure Propagator (X : Chart) where
  ret : Field →ₗ[ℝ] Field
  adv : Field →ₗ[ℝ] Field
  right : ∀ f, X.Test f → ∀ p ∈ X.regular,
    (X.wave (ret f)).val p = f.val p ∧ (X.wave (adv f)).val p = f.val p
  left : ∀ f, X.Test f → ∀ p ∈ X.regular,
    (ret (X.wave f)).val p = f.val p ∧ (adv (X.wave f)).val p = f.val p
  future : ∀ f, X.Test f → ∀ p ∈ X.regular, (ret f).val p ≠ 0 →
    ∃ x ∈ tsupport f.val, X.Before x p
  past : ∀ f, X.Test f → ∀ p ∈ X.regular, (adv f).val p ≠ 0 →
    ∃ x ∈ tsupport f.val, X.Before p x

def smear (X : Chart) (f g : Field) :=
  ∫ p : Event, f.val p * g.val p * X.volumeFactor p

namespace Propagator
variable {X : Chart} (G : Propagator X)

def causal (f : Field) := G.ret f - G.adv f

def form (f g : Field) := smear X f (G.causal g)

def phase (ℏ : ℝ) (f g : Field) :=
  Complex.exp (-Complex.I * (ℏ * G.form f g / 2 : ℝ))

theorem local_zero (f g : Field) (hf : X.Test f) (hg : X.Test g) (hs : X.Spacelike f g) :
    G.form f g = 0 := by
  have hz (p : Event) : f.val p * (G.causal g).val p * X.volumeFactor p = 0 := by
    by_cases hp : f.val p = 0
    · rw [hp, zero_mul, zero_mul]
    have h := subset_tsupport f.val hp
    have hr : (G.ret g).val p = 0 := by
      by_contra he
      obtain ⟨y, hy, hc⟩ := G.future g hg p (hf.2 h) he
      exact (hs p h y hy).2 hc
    have ha : (G.adv g).val p = 0 := by
      by_contra he
      obtain ⟨y, hy, hc⟩ := G.past g hg p (hf.2 h) he
      exact (hs p h y hy).1 hc
    change f.val p * ((G.ret g).val p - (G.adv g).val p) * _ = 0
    rw [hr, ha, sub_self, mul_zero, zero_mul]
  simp only [form, smear, hz, MeasureTheory.integral_zero]

theorem local_phase (ℏ : ℝ) (f g : Field) (hf : X.Test f) (hg : X.Test g)
    (hs : X.Spacelike f g) : G.phase ℏ f g = 1 := by
  simp [phase, G.local_zero f g hf hg hs]

end Propagator

/-- Minimal scalar stress ∂ᵢφ∂ⱼφ − gᵢⱼ(∂φ)²/2. -/
def scalarStress (X : Chart) (φ : Field) (p : Event) (i j : Axis) :=
  let d := fun a => (smoothD 4 a φ).val p
  d i * d j - (X.g i j).val p * (∑ a, ∑ b, (X.inverse a b).val p * d a * d b) / 2

/-- Probes at the regulated level. The spatial location is fixed in
the chosen chart. The time dependence of metric and stress is generated
by the microscopic Hamiltonian. -/
structure Probes (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : ℕ → Type) [∀ n, Fintype (J n)] where
  metric : ∀ n, Spatial → Axis → Axis → Total K (J n) →L[ℂ] Total K (J n)
  stress : ∀ n, Spatial → Axis → Axis → Total K (J n) →L[ℂ] Total K (J n)
  realMetric : ∀ n y i j, IsSelfAdjoint (metric n y i j)
  realStress : ∀ n y i j, IsSelfAdjoint (stress n y i j)
  weyl : ∀ n, Field → Total K (J n) ≃ₗᵢ[ℂ] Total K (J n)

variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace K] [CompleteSpace H]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

namespace Probes
variable (O : Probes K J) (D : Theory H K J)

def word (n : ℕ) (l : List Field) (x : Total K (J n)) :=
  l.foldr (fun f y => O.weyl n f y) x

def state (ψ : H) (l : List Field) (n : ℕ) := O.word n l (D.prepare n ψ)

def characteristic (ψ : H) (l : List Field) (n : ℕ) :=
  ⟪D.prepare n ψ, O.state D ψ l n⟫_ℂ

def stressAt (ψ : H) (l : List Field) (p : Event) (i j : Axis) (n : ℕ) :=
  let x := (D.total n).flow.U (p 0) (O.state D ψ l n)
  ⟪x, O.stress n (space p) i j x⟫_ℂ

/-- A time translation of a spacetime test is implemented by the very
same flow that evolves the collapsing matter. -/
def Covariant : Prop :=
  ∀ n (t : ℝ) (f g : Field), (∀ p, g.val p = f.val (p - t • axis 0)) →
    ∀ x, O.weyl n g x =
      (D.total n).flow.U (-t) (O.weyl n f ((D.total n).flow.U t x))

/-- A physical low-energy test has a bounded root-mean-square
wave number in the specified chart. L is the squared Planck length.
The allowed wave number in Planck units is at most √ε. -/
def Low (X : Chart) (L ε : ℝ) (f : Field) : Prop :=
  X.Test f ∧ L * (∫ p : Event, ∑ i, (smoothD 4 i f).val p ^ 2) ≤ ε * ∫ p : Event, f.val p ^ 2

/-- The spatial L² norm of a source, integrated over coordinate time.
In flat space the wave sent out by the source ħ f carries energy at most
ħ² impulse²/2. -/
def impulse (f : Field) : ℝ :=
  ∫ t : ℝ, Real.sqrt (∫ y : Spatial, f.val (event t y) ^ 2)

/-- A word of low-energy tests that are weak together and close in time. In
flat space all the waves that they send out carry less than ε Planck
energies. With no bound on the strength the relations below would fix the
light cones for good and contradict the loss of mass. The time r is the
light-crossing time G M of the hole. Much later, a pulse that fell in has
moved the horizon and changed the waves that leave near it, so the relations
of one fixed chart need not hold. -/
def Supported (X : Chart) (ℏ L ε r : ℝ) (l : List Field) : Prop :=
  (∀ f ∈ l, Low X L ε f) ∧ Real.sqrt L * (ℏ * (l.map impulse).sum ^ 2) ≤ ε ∧
    ∃ t : ℝ, ∀ f ∈ l, ∀ p ∈ tsupport f.val, |p 0 - t| ≤ r

theorem Supported.swap {X : Chart} {ℏ L ε r : ℝ} {f g : Field} {l : List Field}
    (h : Supported X ℏ L ε r (f :: g :: l)) : Supported X ℏ L ε r (g :: f :: l) := by
  obtain ⟨h,k,t,ht⟩ := h
  simp only [List.map_cons,List.sum_cons] at k
  refine ⟨fun a ha => h a (by simpa only [List.mem_cons,or_left_comm] using ha),?_,
    t,fun a ha => ht a (by simpa only [List.mem_cons,or_left_comm] using ha)⟩
  simpa only [List.map_cons,List.sum_cons,add_left_comm] using k

/-- Regularity and the Weyl relations in the continuum. They are tested
with weak pulses on every state displaced by weak pulses, including the
empty word. -/
structure Scalar (ℏ L ε r : ℝ) (X : Chart) (G : Propagator X) (ψ : H) (φ : Field) : Prop where
  noncommuting : ∃ f g, Supported X ℏ L ε r [f,g] ∧
    4 * ε < ‖G.phase ℏ f g - G.phase ℏ g f‖
  antisymmetric : ∀ f g, X.Test f → X.Test g → G.form f g = -G.form g f
  moments : ∀ l, Supported X ℏ L ε r l → Cauchy (map (O.characteristic D ψ l) atTop)
  zero : ∀ l, Supported X ℏ L ε r l → Tendsto (fun n =>
    ‖O.state D ψ (0 :: l) n - O.state D ψ l n‖) atTop (𝓝 0)
  product : ∀ f g l, Supported X ℏ L ε r (f :: g :: l) →
    ∀ᶠ n in atTop, ‖O.state D ψ (f :: g :: l) n -
      G.phase ℏ f g • O.state D ψ ((f + g) :: l) n‖ ≤ ε
  shell : ∀ f l, X.Test f → Supported X ℏ L ε r (X.wave f :: l) →
    ∀ᶠ n in atTop, ‖O.state D ψ (X.wave f :: l) n - O.state D ψ l n‖ ≤ ε
  regular : ∀ f l, Supported X ℏ L ε r (f :: l) → ContinuousOn (fun t : ℝ =>
    (atTop : Filter ℕ).limUnder (O.characteristic D ψ (t • f :: l))) (Set.Icc (-1) 1)
  mean : ∀ f, Supported X ℏ L ε r [f] → ∃ d : ℂ, HasDerivAt (fun t : ℝ =>
    (atTop : Filter ℕ).limUnder (O.characteristic D ψ [t • f])) d 0 ∧
    ‖d - Complex.I * (smear X f φ : ℂ)‖ ≤ ε * ∫ p : Event, |f.val p|
  equation : ∀ p ∈ X.regular, (X.wave φ).val p = 0

/-- The measured stress cannot be calibrated independently of the
matter sector. A coherent excitation changes its expectation by the
change in the classical stress of the one-point function. The error may
include a fraction ε of the stress already present, because the wave and
the matter attract each other. -/
def Coupled (ℏ L ε r : ℝ) (X : Chart) (G : Propagator X) (ψ : H) (φ : Field)
    (T : Tensor) : Prop :=
  ∀ f, Supported X ℏ L ε r [f] → ∀ p ∈ X.regular, ∀ i j,
    let change := scalarStress X (φ - ℏ • G.causal f) p i j - scalarStress X φ p i j
    ∃ z : ℝ, Tendsto (O.stressAt D ψ [f] p i j) atTop (𝓝 (z : ℂ)) ∧
      |z - (T i j).val p - change| ≤
        ε * (|change| + (∑ a, ∑ b, |(T a b).val p|) + ℏ / r ^ 4)

/-- Read both sides of the gravitational field equation in the same
microscopic history. -/
def Reads (X : Chart) (ψ : H) (T : Tensor) : Prop :=
  ∀ p ∈ X.regular, ∀ i j,
    Tendsto (fun n => D.reading n (p 0) ψ (O.metric n (space p) i j)) atTop
      (𝓝 ((X.g i j).val p : ℂ)) ∧
    Tendsto (O.stressAt D ψ [] p i j) atTop (𝓝 ((T i j).val p : ℂ))

variable {O D} {ℏ L ε r : ℝ} {X : Chart} {G : Propagator X} {ψ : H} {φ : Field}

theorem Scalar.locality (h : O.Scalar D ℏ L ε r X G ψ φ) {f g : Field} {l : List Field}
    (hl : Supported X ℏ L ε r (f :: g :: l)) (hs : X.Spacelike f g) :
    ∀ᶠ n in atTop, ‖O.state D ψ (f :: g :: l) n - O.state D ψ (g :: f :: l) n‖ ≤ 2 * ε := by
  have hr : X.Spacelike g f := fun y hy x hx => (hs x hx y hy).symm
  have hf := (hl.1 f (by simp)).1
  have hg := (hl.1 g (by simp)).1
  have h₁ := h.product f g l hl
  have h₂ := h.product g f l hl.swap
  rw [G.local_phase ℏ f g hf hg hs] at h₁
  rw [G.local_phase ℏ g f hg hf hr, add_comm g f] at h₂
  filter_upwards [h₁, h₂] with n hn hm
  rw [two_mul, ← dist_eq_norm]
  rw [← dist_eq_norm] at hn hm
  exact (dist_triangle _ _ _).trans (add_le_add hn (le_trans (dist_comm _ _).le hm))

/-- An effective commutator is required to be resolvable above the
error budget. This implies a nonzero commutator in the actual histories. -/
theorem Scalar.quantum (h : O.Scalar D ℏ L ε r X G ψ φ) (hψ : ‖ψ‖ = 1) :
    ∃ f g, Supported X ℏ L ε r [f,g] ∧
      ∀ᶠ n in atTop, 2 * ε < ‖O.state D ψ [f,g] n - O.state D ψ [g,f] n‖ := by
  obtain ⟨f,g,hl,he⟩ := h.noncommuting
  refine ⟨f,g,hl,?_⟩
  have h₂ := h.product g f [] hl.swap
  rw [add_comm g f] at h₂
  filter_upwards [h.product f g [] hl, h₂] with n ha hb
  let x := O.state D ψ [f,g] n
  let y := O.state D ψ [g,f] n
  let z := O.state D ψ [f+g] n
  have hz : ‖z‖ = 1 := by simp [z, state, word, hψ]
  have hu := dist_triangle (G.phase ℏ f g • z) x (G.phase ℏ g f • z)
  have hv := dist_triangle x y (G.phase ℏ g f • z)
  rw [dist_comm _ x, dist_eq_norm, ← sub_smul, norm_smul, hz, mul_one] at hu
  simp only [dist_eq_norm] at hu hv
  change ‖x - G.phase ℏ f g • z‖ ≤ ε at ha
  change ‖y - G.phase ℏ g f • z‖ ≤ ε at hb
  change 2 * ε < ‖x-y‖
  linarith

end Probes

/-- Bounds in the chosen regular chart. The residual has units of
curvature. Its scale includes the first quantum backreaction order.
The stress tensor includes the effective gravitational wave stress. -/
structure Einstein (G ℏ mass ε : ℝ) (X : Chart) (T : Tensor) : Prop where
  symmetric : Tᵀ = T
  conserved : ∀ i, ∀ p ∈ X.regular,
    (divergence (smoothD 4) X.connection X.inverse T i).val p = 0
  low : ∀ p ∈ X.regular, ∀ i j k l,
    ℏ * G * |(curvature (smoothD 4) X.connection i j k l).val p| ≤ ε
  equation : ∀ p ∈ X.regular, ∀ i j,
    |(X.einsteinTensor i j).val p - 8 * Real.pi * G * (T i j).val p| ≤
      ε * (ℏ * G / (G * mass) ^ 4 + 8 * Real.pi * G * |(T i j).val p|)

end
end Theory.EvaporationField
