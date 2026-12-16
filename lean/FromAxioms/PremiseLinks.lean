import FromAxioms.Links
import FromAxioms.FrameLines
import FromAxioms.SignalFrames
import FromAxioms.SpinStatistics
import FromAxioms.Soft
import FromAxioms.Unruh
import FromAxioms.Raychaudhuri

/-!
# Premises of Part two and later, stated as Lean definitions

Each assumed box, and each axiom where it is used, is written here as a named statement. Each
theorem below takes that statement as a hypothesis and gives the result of the box that rests
on it. So the arrow from the premise to the box is a Lean proof, not only words. Each bundle
of hypotheses comes with an example where it holds.

Nothing new is assumed. Every step that is cited and not proved stays a hypothesis.

The time part of frame symmetry, fed to the Schrodinger equation, belongs to Part one. causal locality read as a bound
on clock signals is `SignalFrames.ClockSignals`, which `SignalFrames.top_speed` takes.
-/

namespace FromAxioms.PremiseLinks

open Matrix Filter Topology

noncomputable section

/-! ## The frame assumptions of the one-dimensional proofs -/

section Frames

open FrameLines Relativity

/-- **The frame assumptions of the one-dimensional proofs.** Each change of frame is
continuous, and it keeps the direction of the `x` axis: the image of the unit of place lies
on the positive side of the image of the origin event. `SignalFrames` derives both. -/
def ContinuousKeepsAxis (Vel : Set ℝ) (φ : ℝ → Event → Event) : Prop :=
  (∀ v ∈ Vel, Continuous (φ v)) ∧ ∀ v ∈ Vel, 0 < φ v ![1, 0] 0 - φ v 0 0

/-- **Galileo or Einstein from frame symmetry and `ContinuousKeepsAxis`.** frame symmetry supplies homogeneity and
the relativity principle for the maps. `ContinuousKeepsAxis` supplies continuity and the
kept axis. -/
theorem galileo_or_einstein_of_given_linear (Vel : Set ℝ) (φ : ℝ → Event → Event)
    (hom : ∀ v ∈ Vel, Homogeneous (φ v)) (origin : ∀ v ∈ Vel, OriginMoves (φ v) v)
    (h : MapRelativity Vel φ) (clock : ∀ v ∈ Vel, φ v 0 = 0)
    (hlin : ContinuousKeepsAxis Vel φ) :
    (∀ v ∈ Vel, ∀ x t : ℝ, φ v ![x, t] = ![x - v * t, t]) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Vel, |v| < c ∧ ∀ x t : ℝ,
        φ v ![x, t] = ![gam c v * (x - v * t), gam c v * (t - v * x / c ^ 2)] := by
  refine galileo_or_einstein_of_maps Vel φ (fun v hv => ⟨hom v hv, hlin.1 v hv, origin v hv⟩)
    h clock fun v hv => ?_
  have h2 := hlin.2 v hv
  have h0 : φ v 0 0 = 0 := by rw [clock v hv]; rfl
  rwa [h0, sub_zero] at h2

/-- The hypotheses can hold: the Lorentz maps meet every hypothesis of
`galileo_or_einstein_of_given_linear`, `ContinuousKeepsAxis` included. -/
theorem given_linear_can_hold (c : ℝ) (hc : 0 < c) :
    (∀ v ∈ (lorentz c).Vel, Homogeneous (mapsOf (lorentz c) v)) ∧
      (∀ v ∈ (lorentz c).Vel, OriginMoves (mapsOf (lorentz c) v) v) ∧
      MapRelativity (lorentz c).Vel (mapsOf (lorentz c)) ∧
      (∀ v ∈ (lorentz c).Vel, mapsOf (lorentz c) v 0 = 0) ∧
      ContinuousKeepsAxis (lorentz c).Vel (mapsOf (lorentz c)) := by
  obtain ⟨hf, hrel, h0, hax⟩ := lorentz_maps_meet_hypotheses c hc
  refine ⟨fun v hv => (hf v hv).homogeneous, fun v hv => (hf v hv).origin, hrel, h0,
    fun v hv => (hf v hv).continuous, fun v hv => ?_⟩
  have e : mapsOf (lorentz c) v 0 0 = 0 := by rw [h0 v hv]; rfl
  rw [e, sub_zero]
  exact hax v hv

/-- **The top speed from causal locality read as clock signals.** As `SignalFrames.top_speed`, with the
clock signals (`sig`), causal locality's reading, taken as a hypothesis of its own. -/
theorem top_speed_of_clock_signals {Vel : Set ℝ} {φ : ℝ → Event → Event} {s : ℝ} (hs : 0 < s)
    (h : MapRelativity Vel φ) (hom : ∀ v ∈ Vel, Homogeneous (φ v))
    (origin : ∀ v ∈ Vel, OriginMoves (φ v) v)
    (sig : ∀ v ∈ Vel, SignalFrames.ClockSignals s (φ v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Vel, |v| < c ∧
      (framesOf Vel φ).C v = -(v / c ^ 2) * (framesOf Vel φ).A v ∧
      (v + c) / (1 + v * c / c ^ 2) = c :=
  SignalFrames.top_speed ⟨hs, h, hom, origin, sig⟩

end Frames

/-! ## causal locality for operations: what is done here does not change the odds there -/

section NoSignal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **causal locality for one operation and one test.** A reversible operation `U` done at one place does
not change the odds `⟪ψ, P ψ⟫` of a test `P` made where no signal from it can arrive, in any
state `ψ`. -/
def NoSignal (U : E ≃ₗ[ℂ] E) (P : E →ₗ[ℂ] E) : Prop :=
  ∀ ψ : E, inner ℂ (U ψ) (P (U ψ)) = inner ℂ ψ (P ψ)

/-- **No signal means the operation and the test commute.** If the reversible operation `U`
keeps inner products and cannot change the odds of `P` in any state, then doing `U` and then
`P` is the same as doing `P` and then `U`. This is the step from causal locality to the rule that
observables at places no signal can join commute. -/
theorem commute_of_noSignal (U : E ≃ₗ[ℂ] E) (P : E →ₗ[ℂ] E)
    (hU : ∀ x y : E, inner ℂ (U x) (U y) = inner ℂ x y) (h : NoSignal U P) :
    P ∘ₗ (U : E →ₗ[ℂ] E) = (U : E →ₗ[ℂ] E) ∘ₗ P := by
  have key : P = (U : E →ₗ[ℂ] E) ∘ₗ P ∘ₗ (U.symm : E →ₗ[ℂ] E) := by
    refine (ext_inner_map _ _).mp fun χ => ?_
    have h1 := h (U.symm χ)
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 := hU (U.symm χ) (P (U.symm χ))
    rw [LinearEquiv.apply_symm_apply] at h2
    have h3 : inner ℂ χ (P χ) = inner ℂ χ (U (P (U.symm χ))) := h1.trans h2.symm
    have h4 := congrArg (starRingEnd ℂ) h3
    rw [inner_conj_symm, inner_conj_symm] at h4
    simpa using h4
  ext ψ
  have := congrArg (fun T : E →ₗ[ℂ] E => T (U ψ)) key
  simpa using this

/-- The hypotheses can hold: doing nothing keeps inner products and sends no signal. -/
theorem noSignal_can_hold (P : E →ₗ[ℂ] E) :
    (∀ x y : E, inner ℂ (LinearEquiv.refl ℂ E x) (LinearEquiv.refl ℂ E y) = inner ℂ x y) ∧
      NoSignal (LinearEquiv.refl ℂ E) P :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

end NoSignal

/-! ## Spin and statistics: causal locality, the energy bound and the assumed free field -/

section SpinStatistics

open SpinStatistics
open scoped ComplexOrder

/-- **causal locality read for a free field.** The vacuum value `C x` of the commutator or anticommutator
of the field at two events a displacement `x` apart vanishes whenever no signal can join
them, that is, whenever `x` is spacelike. Pauli's postulate (II) and Weinberg's Section 5.1
pass from observables to the field. That step is cited, not proved here. -/
def Microcausal (C : (Fin 4 → ℝ) → ℂ) : Prop :=
  ∀ x, 0 < interval x → C x = 0

/-- **The assumed box on the free field.** The particle part of the field has weight `κ`, the
antiparticle part weight `lam`, not both zero. The vacuum value of the commutator (`ζ = -1`)
or anticommutator (`ζ = 1`) is `|κ|² D(x) + ζ ε |lam|² D(-x)`, where `ε` is the parity of
the spin sum. And `D` is not zero at some spacelike displacement. -/
structure GivenField (C D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ) : Prop where
  weights : κ ≠ 0 ∨ lam ≠ 0
  form : ∀ x, C x = ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x)
  nonzero : ∃ x, 0 < interval x ∧ D x ≠ 0

/-- **Spin fixes the sign, from causal locality and the free field.** If the field obeys causal locality in the form
`Microcausal`, has the assumed form, and its `D` is the same in every proper frame that keeps
the direction of time, then `ζ ε = -1` and the antiparticle has the same weight as the
particle. -/
theorem statistics_from_microcausality (C D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)
    (hCausal : Microcausal C) (hF : GivenField C D κ lam ε ζ)
    (hD : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1) :
    ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖ := by
  obtain ⟨x, hx, hDx⟩ := hF.nonzero
  exact statistics_from_frame_invariance D hD x hx hDx κ lam hF.weights ε ζ hε hζ
    ((hF.form x).symm.trans (hCausal x hx))

/-- The hypotheses can hold: a constant `D`, equal weights, an even spin sum and the
commutator. The combination is then zero everywhere. -/
theorem free_field_can_hold :
    Microcausal (fun _ => 0) ∧ GivenField (fun _ => 0) (fun _ => 1) 1 1 1 (-1) ∧
      ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
        ∀ x, (fun _ => (1 : ℂ)) (Λ *ᵥ x) = (fun _ => (1 : ℂ)) x := by
  refine ⟨fun _ _ => rfl, ⟨Or.inl one_ne_zero, fun x => ?_, ?_⟩, fun _ _ _ _ _ => rfl⟩
  · norm_num
  · refine ⟨![0, 1, 0, 0], ?_, one_ne_zero⟩
    simp [interval]

/-- No energy in the set lies below the selected lower bound.
The bound need not belong to the spectrum. -/
def EnergyFloor (energies : Set ℝ) (e₀ : ℝ) : Prop :=
  ∀ e ∈ energies, e₀ ≤ e

/-- **The boson rule for spin 1/2 breaks the energy bound.** Let the antiparticle operators obey the rule of
bosons, `b b† - b† b = 1`, and let some state be empty of antiparticles. In a state with no
particles the energy, in units of `ω` and up to a constant, is `-b b†`. Its values then have
no floor at all. -/
theorem boson_rule_has_no_floor {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b bd : V →ₗ[ℂ] V) (hcomm : ∀ v, b (bd v) - bd (b v) = v)
    (vac : V) (hvac : b vac = 0) (hne : vac ≠ 0) :
    ¬ ∃ e₀, EnergyFloor {μ : ℝ | ∃ w : V, w ≠ 0 ∧ -(b (bd w)) = (μ : ℂ) • w} e₀ := by
  rintro ⟨e₀, hfloor⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-e₀)
  obtain ⟨w, hw, hval⟩ := commutator_energy_has_no_floor b bd hcomm vac hvac hne n
  have hmem : (-((n : ℝ) + 1)) ∈ {μ : ℝ | ∃ w : V, w ≠ 0 ∧ -(b (bd w)) = (μ : ℂ) • w} :=
    ⟨w, hw, by rw [hval]; push_cast; rfl⟩
  have := hfloor _ hmem
  linarith

/-- **The fermion rule meets the energy bound.** With `b b† + b† b = 1` every value of the energy
`a† a - b b† + 1` is at least `0`, so its values have the floor that the energy bound asks for. -/
theorem fermion_rule_meets_floor {n : Type*} [Fintype n] [DecidableEq n]
    (a b : Matrix n n ℂ) (hb : b * bᴴ + bᴴ * b = 1) :
    EnergyFloor {μ : ℝ | ∃ w : n → ℂ, w ≠ 0 ∧ (aᴴ * a - b * bᴴ + 1) *ᵥ w = (μ : ℂ) • w} 0 := by
  rintro μ ⟨w, hw, hμ⟩
  have h0 := (fermion_energy_has_a_floor a b hb).dotProduct_mulVec_nonneg w
  rw [hμ, dotProduct_smul, smul_eq_mul] at h0
  have hs : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr hw
  rw [Complex.le_def] at h0
  rw [Complex.lt_def] at hs
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h0 hs
  nlinarith [h0.1, hs.1]

/-- The hypotheses of both rules can hold. The rule of bosons holds for the derivative and
multiplication by `X` on polynomials, with the constant `1` empty. The rule of fermions holds
for a two by two matrix. -/
theorem statistics_rules_can_hold :
    (∃ (b bd : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (vac : Polynomial ℂ),
      (∀ v, b (bd v) - bd (b v) = v) ∧ b vac = 0 ∧ vac ≠ 0) ∧
      ∃ b : Matrix (Fin 2) (Fin 2) ℂ, b * bᴴ + bᴴ * b = 1 :=
  ⟨boson_mode_exists, fermion_mode_exists⟩

end SpinStatistics

/-! ## the energy bound makes masses attract -/

section PushPull

/-- **Masses attract, from the energy bound.** Measure the energy of each body at rest from the floor `e₀`,
so its mass is `e - e₀`. If the energy bound puts no energy below `e₀` and each body has energy other than
`e₀`, both masses are positive, and the exchange of a spin-2 carrier gives a negative
potential energy: the bodies pull together. The carrier is the copy of the two-site lattice
field of `Links.like_charges_repel_and_masses_attract`, with mass parameter `mass`. -/
theorem masses_attract_of_floor (mass : ℝ) (hmass : mass ≠ 0) (energies : Set ℝ) (e₀ : ℝ)
    (hFloor : EnergyFloor energies e₀) (e₁ e₂ : ℝ) (h₁ : e₁ ∈ energies) (h₂ : e₂ ∈ energies)
    (hne₁ : e₁ ≠ e₀) (hne₂ : e₂ ≠ e₀) :
    Links.pairPotential (QuantumField.twoSiteG mass) Links.spinTwoCopyWeight 0 1
        (Links.spinTwoCopySource (Forces.staticStress (e₁ - e₀)))
        (Links.spinTwoCopySource (Forces.staticStress (e₂ - e₀))) < 0 := by
  have p₁ : 0 < e₁ - e₀ := sub_pos.mpr (lt_of_le_of_ne (hFloor e₁ h₁) (Ne.symm hne₁))
  have p₂ : 0 < e₂ - e₀ := sub_pos.mpr (lt_of_le_of_ne (hFloor e₂ h₂) (Ne.symm hne₂))
  exact (Links.like_charges_repel_and_masses_attract mass hmass (e₁ := 1) (e₂ := 1)
    (by norm_num) (mul_pos p₁ p₂)).2

/-- The hypotheses can hold: the energies `0` and `1`, with the floor at `0`, and two bodies
of energy `1`. -/
theorem floor_can_hold :
    EnergyFloor {0, 1} 0 ∧ (1 : ℝ) ∈ ({0, 1} : Set ℝ) ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨fun e he => ?_, by simp, one_ne_zero⟩
  rcases he with rfl | rfl <;> norm_num

end PushPull

/-! ## The assumed vertex and propagator give the soft factor -/

section Vertex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The vertex where a carrier of spin 1 meets a spinless line: `e (p + p')·ε`. Here `B` is the
product of two momenta. -/
def scalarVertex (B : LinearMap.BilinForm ℝ V) (e : ℝ) (p p' ε : V) : ℝ := e * B (p + p') ε

/-- The vertex where a carrier of spin 2 meets a spinless line: `g [ε(p, p') + ε(p', p)]`. -/
def gravitonVertex (g : ℝ) (ε : LinearMap.BilinForm ℝ V) (p p' : V) : ℝ :=
  g * (ε p p' + ε p' p)

/-- The propagator of a particle of mass `m` with momentum `k`: `1 / (k² + m²)`. -/
def propagator (B : LinearMap.BilinForm ℝ V) (m : ℝ) (k : V) : ℝ := 1 / (B k k + m ^ 2)

/-- The carrier has no mass and its polarization is across its momentum. -/
def MasslessTransverse (B : LinearMap.BilinForm ℝ V) (q ε : V) : Prop :=
  B q q = 0 ∧ B q ε = 0

/-- **The soft factor from the assumed rules, spin 1.** Vertex times propagator, for a line of
mass `m` that leaves with momentum `p` after giving off a soft carrier `q`, is `e p·ε / p·q`. -/
theorem soft_factor_from_vertex (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (p q ε : V) (m e : ℝ) (hp : B p p = -m ^ 2) (hq : MasslessTransverse B q ε) :
    scalarVertex B e p (p + q) ε * propagator B m (p + q) = e * (B p ε / B p q) := by
  rw [← Soft.scalar_soft_factor_outgoing B hB p q ε m e hp hq.1 hq.2, scalarVertex, propagator,
    mul_one_div]

/-- **The soft factor from the assumed rules, spin 2.** With a symmetric polarization that is
across `q`, vertex times propagator is `g ε(p, p) / p·q`. Zero trace is not needed here. -/
theorem graviton_soft_factor_from_vertex (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ a b, B a b = B b a) (ε : LinearMap.BilinForm ℝ V) (hεs : ∀ a b, ε a b = ε b a)
    (p q : V) (m g : ℝ) (hp : B p p = -m ^ 2) (hq : B q q = 0) (hεq : ∀ v, ε q v = 0) :
    gravitonVertex g ε p (p + q) * propagator B m (p + q) = g * (ε p p / B p q) := by
  have h := Soft.graviton_soft_factor_outgoing B hB ε hεs p q m g 0 hp hq hεq rfl
  rw [zero_mul, sub_zero] at h
  rw [← h, gravitonVertex, propagator, mul_one_div]

/-- The hypotheses of `soft_factor_from_vertex` can hold, with a factor that is not zero. In
Minkowski space the line `(3, 0, 2, 2)` has mass `1`, the carrier `(1, 0, 0, 1)` has no mass,
and the polarization `(0, 0, 1, 0)` is across it. -/
theorem massless_transverse_can_hold :
    (∀ a b, Forces.minkowski a b = Forces.minkowski b a) ∧
      Forces.minkowski ![3, 0, 2, 2] ![3, 0, 2, 2] = -1 ^ 2 ∧
      MasslessTransverse Forces.minkowski ![1, 0, 0, 1] ![0, 0, 1, 0] ∧
      Forces.minkowski ![3, 0, 2, 2] ![0, 0, 1, 0] ≠ 0 ∧
      Forces.minkowski ![3, 0, 2, 2] ![1, 0, 0, 1] ≠ 0 := by
  refine ⟨fun a b => ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Forces.minkowski_apply] <;> norm_num
  ring

/-- The polarization `ε(a, b) = a₂ b₂` of a carrier of spin 2. -/
def transversePolarization : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => a 2 * b 2)
    (by intro a a' b; simp only [Pi.add_apply]; ring)
    (by intro c a b; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a b b'; simp only [Pi.add_apply]; ring)
    (by intro c a b; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The hypotheses of `graviton_soft_factor_from_vertex` can hold, with a factor that is not
zero: the line `(3, 0, 2, 2)` of mass `1`, the carrier `(1, 0, 0, 1)` and the symmetric
polarization `transversePolarization`, which is across the carrier. -/
theorem graviton_rules_can_hold :
    (∀ a b, Forces.minkowski a b = Forces.minkowski b a) ∧
      (∀ a b, transversePolarization a b = transversePolarization b a) ∧
      Forces.minkowski ![3, 0, 2, 2] ![3, 0, 2, 2] = -1 ^ 2 ∧
      Forces.minkowski ![1, 0, 0, 1] ![1, 0, 0, 1] = 0 ∧
      (∀ v, transversePolarization ![1, 0, 0, 1] v = 0) ∧
      transversePolarization ![3, 0, 2, 2] ![3, 0, 2, 2] ≠ 0 ∧
      Forces.minkowski ![3, 0, 2, 2] ![1, 0, 0, 1] ≠ 0 := by
  refine ⟨fun a b => ?_, fun a b => ?_, ?_, ?_, fun v => ?_, ?_, ?_⟩ <;>
    simp [Forces.minkowski_apply, transversePolarization] <;> norm_num
  · ring
  · ring

end Vertex

/-! ## Two derivatives: the searched equations are linear with two derivatives -/

section TwoDerivatives

open Forces

/-- The spin-1 candidate has exactly two derivatives: scaling the wave vector by `t` scales it
by `t²`. -/
theorem candidate1_two_derivatives (a b t : ℝ) (k A : Fin 4 → ℝ) (μ : Fin 4) :
    candidate1 a b (t • k) A μ = t ^ 2 * candidate1 a b k A μ := by
  simp only [candidate1, ksq, kdot, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  ring

/-- The spin-1 candidate is linear in the field. -/
theorem candidate1_linear (a b c : ℝ) (k A A' : Fin 4 → ℝ) (μ : Fin 4) :
    candidate1 a b k (A + c • A') μ = candidate1 a b k A μ + c * candidate1 a b k A' μ := by
  simp only [candidate1, ksq, kdot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The spin-2 candidate has exactly two derivatives. -/
theorem candidate_two_derivatives (a b c d e t : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    candidate a b c d e (t • k) h μ ν = t ^ 2 * candidate a b c d e k h μ ν := by
  simp only [candidate, ksq, contract, contract2, Fin.sum_univ_four, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The spin-2 candidate is linear in the field. -/
theorem candidate_linear (a b c d e s : ℝ) (k : Fin 4 → ℝ) (h h' : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    candidate a b c d e k (h + s • h') μ ν
      = candidate a b c d e k h μ ν + s * candidate a b c d e k h' μ ν := by
  simp only [candidate, ksq, contract, contract2, tr, Fin.sum_univ_four, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end TwoDerivatives

/-! ## The state near a black hole's horizon -/

section HorizonState

open Unruh

/-- **The assumed box on the state near the horizon.** A static observer just outside the
horizon has proper acceleration `a`. Their clock runs slow against Killing time `t` by the
factor `κ / a`, where `κ` is the surface gravity. The assumption is that the fields there are
in the state that freely falling observers see as empty, so the two-point function `W`, read
in Killing time, is the vacuum function of an observer with acceleration `a` at the proper
time `(κ / a) t`. That the redshift factor near the horizon is `κ / a` is standard (Wald, Quantum
Field Theory in Curved Spacetime and Black Hole Thermodynamics, 1994) and is not formalized
here. -/
def EmptyToFallers (c a κ : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ t : ℂ, W t = vacuumOnWorldline c a (((κ / a : ℝ) : ℂ) * t)

/-- In Killing time the function is a fixed multiple of the vacuum function with acceleration
`κ`. -/
theorem rescale (c a κ : ℝ) (ha : a ≠ 0) (hκ : κ ≠ 0) (t : ℂ) :
    vacuumOnWorldline c a (((κ / a : ℝ) : ℂ) * t)
      = ((a ^ 2 / κ ^ 2 : ℝ) : ℂ) * vacuumOnWorldline c κ t := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have h : (a : ℂ) * (((κ / a : ℝ) : ℂ) * t) = (κ : ℂ) * t := by
    push_cast
    field_simp
  unfold vacuumOnWorldline
  rw [h]
  push_cast
  field_simp

/-- **A black hole has Hawking's temperature, from the assumed state.** Let the state near the
horizon of a black hole of mass `M` be empty to freely falling observers, with `κ` the surface
gravity. Then in Killing time the two-point function repeats in imaginary time with period
`2 π c / κ`, no smaller step repeats it, and the temperature of that period is Hawking's. -/
theorem hawking_from_state (G hbar c kB M a : ℝ) (hG : 0 < G) (hc : 0 < c) (hk : 0 < kB)
    (hM : 0 < M) (ha : a ≠ 0) (W : ℂ → ℂ)
    (hW : EmptyToFallers c a (surfaceGravity c (2 * G * M / c ^ 2)) W) :
    (∀ t : ℂ, W (t + ((2 * Real.pi * c / surfaceGravity c (2 * G * M / c ^ 2) : ℝ) : ℂ)
        * Complex.I) = W t) ∧
      (∀ b : ℝ, 0 < b → b < 2 * Real.pi * c / surfaceGravity c (2 * G * M / c ^ 2) →
        ∀ s : ℝ, s ≠ 0 → W ((s : ℂ) + (b : ℂ) * Complex.I) ≠ W (s : ℂ)) ∧
      kmsTemperature hbar kB (2 * Real.pi * c / surfaceGravity c (2 * G * M / c ^ 2))
        = Scales.temperature G hbar c kB M := by
  have hκ : 0 < surfaceGravity c (2 * G * M / c ^ 2) := by
    rw [surfaceGravity_schwarzschild G c M hG hc hM]
    positivity
  set κ := surfaceGravity c (2 * G * M / c ^ 2) with hκdef
  have hf : ((a ^ 2 / κ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : a ^ 2 / κ ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  refine ⟨fun t => ?_, fun b hb hlt s hs => ?_, hawking_temperature G hbar c kB M hG hc hk hM⟩
  · rw [hW, hW, rescale c a κ ha hκ.ne', rescale c a κ ha hκ.ne',
      vacuumOnWorldline_periodic c κ hc.ne' hκ.ne']
  · rw [hW, hW, rescale c a κ ha hκ.ne', rescale c a κ ha hκ.ne']
    intro heq
    exact (vacuumOnWorldline_no_smaller_period c κ b hc hκ hb hlt s hs).2.2
      (mul_left_cancel₀ hf heq)

/-- The assumption can hold: take `W` to be the rescaled vacuum function itself. -/
theorem empty_to_fallers_can_hold (c a κ : ℝ) :
    EmptyToFallers c a κ (fun t => vacuumOnWorldline c a (((κ / a : ℝ) : ℂ) * t)) :=
  fun _ => rfl

end HorizonState

/-! ## The local heat law in Jacobson's argument -/

section LocalHeat

open Horizon Raychaudhuri

/-- **The assumed box on local heat.** Over every short stretch of a thin bundle of light rays
that ends at the point, the heat that crosses equals the temperature `ħ κ / (2 π)` times the
entropy gained, and the entropy gained is `η` times the area gained. -/
def LocalHeat (hbar η κ : ℝ) (θ Tk : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), heat κ Tk ε = hbar * κ / (2 * Real.pi) * (η * areaChange θ ε)

/-- **Einstein's equation from the local heat law, for any `η`.** With the local heat law on
every light ray through a point, and the geometric hypotheses of `jacobson_geometric_half`,
`R + f g = 8 π G T` at that point for one number `f`, with Newton's constant `G = 1/(4 ħ η)`. -/
theorem einstein_from_local_heat
    (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (hR : Ric.IsSymm) (hT : T.IsSymm)
    (hbar η κ : ℝ) (hh : hbar ≠ 0) (hη : η ≠ 0) (hκ : κ ≠ 0)
    (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (hdev : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s)
    (hdet : ∀ k, IsLightRay k → (J k 0).det ≠ 0)
    (hpar : ∀ k, IsLightRay k → deformation (J k) (J' k) 0 = 0)
    (htidal : ∀ k, IsLightRay k → (K k 0).trace = quad Ric k)
    (hflux : ∀ k, IsLightRay k → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s)
    (hheat : ∀ k, IsLightRay k → LocalHeat hbar η κ (expansion (J k) (J' k)) (Tk k)) :
    ∃ f : ℝ, Ric + f • eta = (8 * Real.pi * (1 / (4 * hbar * η))) • T := by
  have hG : 1 / (4 * hbar * η) ≠ 0 := by positivity
  have hq : 1 / (4 * hbar * (1 / (4 * hbar * η))) = η := by field_simp
  refine jacobson_geometric_half Ric T hR hT hbar (1 / (4 * hbar * η)) κ hh hG hκ J J' K Tk
    hdev hdet hpar htidal hflux hTc fun k hk => (hheat k hk).mono fun ε hε => ?_
  rw [hε, hq]

/-- The hypotheses can hold: wherever Einstein's equation holds at a point, there are bundles
and flows that meet every hypothesis of `einstein_from_local_heat`, with `η = 1/(4 ħ G)`. -/
theorem local_heat_can_hold (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (f hbar G κ : ℝ)
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hE : Ric + f • eta = (8 * Real.pi * G) • T) :
    ∃ (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s) ∧
      (∀ k, IsLightRay k → (J k 0).det ≠ 0) ∧
      (∀ k, IsLightRay k → deformation (J k) (J' k) 0 = 0) ∧
      (∀ k, IsLightRay k → (K k 0).trace = quad Ric k) ∧
      (∀ k, IsLightRay k → Tk k 0 = quad T k) ∧
      (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s) ∧
      ∀ k, IsLightRay k →
        LocalHeat hbar (1 / (4 * hbar * G)) κ (expansion (J k) (J' k)) (Tk k) :=
  jacobson_assumptions_can_hold Ric T f hbar G κ hh hG hE

end LocalHeat

end

end FromAxioms.PremiseLinks
