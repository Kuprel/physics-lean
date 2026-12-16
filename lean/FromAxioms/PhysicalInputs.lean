import FromAxioms.BTZ
import FromAxioms.PhysicalLinks

/-!
# What follows from the inputs on the map

The assumptions below specify which part of a physical model each argument
uses. The field content, the diagrams, the thermal identification and the
two entropy prescriptions are premises, never consequences of the algebra.
-/
namespace FromAxioms.PhysicalInputs
open Matrix Forces QEDScattering
noncomputable section

/-- In the spin-two model, at least one kind actually sources the field.
PhysicalConsequences.has_source supplies this under a separate response hypothesis. -/
def HasSource {ι : Type*} (g : ι → ℝ) : Prop := ∃ i, g i ≠ 0

/-- One physical collision tests the soft factor in two directions. -/
def Collision (a b : ℝ) : Prop :=
  ∃ E F k θ : ℝ, 0 < E ∧ 0 < F ∧ k ≠ 0 ∧ Real.sin θ ≠ 0 ∧
    ∀ q ∈ ({qUp, qDown} : Set Four),
      Invariant2 minkowski ![-1,-1,1,1] ![a,b,a,b]
        ![pA E k, pB F k, pA' E k θ, pB' F k θ] q

/-- A chain of deflecting collisions is enough. Species that never
meet directly still have the same coupling if a chain connects them. -/
theorem universal_on_connected_species {ι : Type*} (g : ι → ℝ)
    (source : HasSource g) (meet : ι → ι → Prop)
    (connected : ∀ i j, Relation.EqvGen meet i j)
    (test : ∀ i j, meet i j → Collision (g i) (g j)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c := by
  have equal (i j) (h : Relation.EqvGen meet i j) : g i = g j := by
    induction h with
    | rel i j hij =>
      obtain ⟨E,F,k,θ,hE,hF,hk,hθ,hu⟩ := test i j hij
      exact (equivalence_principle_iff E F k θ _ _ hE hF hk hθ).mp
        ⟨hu qUp (by simp),hu qDown (by simp)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  obtain ⟨i,hi⟩ := source
  exact ⟨g i,hi,fun j => equal j i (connected j i)⟩

/-- The photon is a massless vector. The operator below is on four-vectors. -/
def MasslessPhoton (m : ℝ) : Prop := m = 0

/-- Specify the two possible derivative terms in this model and allow a
mass term before choosing the species. -/
def VectorEquation (D : Four → Four → Four) (a b m : ℝ) : Prop :=
  ∀ k A μ, D k A μ = candidate1 a b k A μ + m ^ 2 * A μ

theorem maxwell_for_photon (D : Four → Four → Four) (a b m : ℝ)
    (form : VectorEquation D a b m) (photon : MasslessPhoton m) :
    (∀ k A, ∑ μ, sgn μ * k μ * D k A μ = 0) ↔ b = -a := by
  have hd : D = candidate1 a b := by
    funext k A μ
    rw [form,show m = 0 from photon]
    ring
  rw [hd, maxwell_unique]

/-- A charged species in the measured cast. -/
def Charged (q : ℝ) : Prop := q ≠ 0

theorem like_charge_exchange (ξ q : ℝ) (h : Charged q) (k : Four) (h0 : k 0 = 0)
    (hk : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0) :
    0 < exchange ξ k ![q,0,0,0] ![q,0,0,0] :=
  (static_exchange_sign ξ q q k h0 hk).1.mpr (mul_self_pos.mpr h)

/-- The chosen two tree diagrams describe the amplitude in this normalization. -/
def TreeCompton (A : Four → Four → ℂ) (m : ℝ) (p k k' : Four) (u v : Spinor) : Prop :=
  ∀ a b, A a b = compton m p k k' a b u v

theorem gauge_of_tree (A : Four → Four → ℂ) (m : ℝ) (p p' k k' a b : Four) (u v : Spinor)
    (tree : TreeCompton A m p k k' u v) (hP : p + k = p' + k')
    (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m p' = 0)
    (hs : Soft.dot (p + k) (p + k) + m ^ 2 ≠ 0)
    (ht : Soft.dot (p - k') (p - k') + m ^ 2 ≠ 0) (c d : ℝ) :
    A (a + c • k) (b + d • k') = A a b := by
  rw [tree, tree, compton_gauge m p p' k k' a b u v hP hu hv hs ht]

def OnePhoton (V : Four → ℝ) (ξ q₁ q₂ : ℝ) : Prop :=
  ∀ k, k 0 = 0 → ksq k ≠ 0 → V k = exchange ξ k ![q₁,0,0,0] ![q₂,0,0,0]

theorem energy_of_one_photon (V : Four → ℝ) (ξ q₁ q₂ : ℝ)
    (rule : OnePhoton V ξ q₁ q₂) (k : Four) (h0 : k 0 = 0) (hk : ksq k ≠ 0) :
    V k = q₁ * q₂ / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  rw [rule k h0 hk,static_exchange _ _ _ _ h0]

/-- The scalar correlator and the interpretation of its least positive period
as a temperature are independent physical inputs. -/
def ThermalReading (W : ℂ → ℂ) (T hbar kB : ℝ) : Prop :=
  ∀ P : ℝ, IsLeast {b : ℝ | 0 < b ∧
    ∀ s : ℝ, s ≠ 0 → W (s + b * Complex.I) = W s} P →
    T = Unruh.kmsTemperature hbar kB P

theorem temperature_of_correlator (W : ℂ → ℂ) (T hbar kB c a : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hk : kB ≠ 0)
    (vacuum : W = Unruh.vacuumOnWorldline c a) (thermal : ThermalReading W T hbar kB) :
    T = hbar * a / (2 * Real.pi * c * kB) := by
  subst W
  rw [← Unruh.unruh_temperature hbar c kB a hc.ne' ha.ne' hk]
  refine thermal _ ⟨⟨by positivity,fun s _ =>
    Unruh.vacuumOnWorldline_periodic c a hc.ne' ha.ne' s⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  by_contra! hlt
  exact (Unruh.vacuumOnWorldline_no_smaller_period c a b hc ha hb hlt 1 one_ne_zero).2.2
    (hb' 1 one_ne_zero)

/-- The entropy assignment on one regulated interval. -/
def IntervalRule (S L G ℓ ε : ℝ) : Prop := S = Holography.surfaceLength L ℓ ε / (4 * G)

theorem interval_of_rule (S L G ℓ ε : ℝ) (h : IntervalRule S L G ℓ ε)
    (hG : G ≠ 0) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    S = Holography.brownHenneaux L G / 3 *
      Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε)) :=
  Eq.trans h (Holography.interval_entropy L G ℓ ε hG hε hℓ)

/-- A bound on the remainder is carried through unchanged, so comparing
the leading term does not assert an exact microscopic count. -/
def CardyEstimate (S δ L G p q : ℝ) : Prop :=
  |S - BTZ.cardy (Holography.brownHenneaux L G)
    ((BTZ.mass L G p q * L + BTZ.spin L G p q) / 2)
    ((BTZ.mass L G p q * L - BTZ.spin L G p q) / 2)| ≤ δ

theorem entropy_of_count (S δ L G p q : ℝ) (h : CardyEstimate S δ L G p q)
    (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p) :
    |S - BTZ.entropy G p| ≤ δ := by
  unfold CardyEstimate at h
  rwa [BTZ.rotating_cardy hL hG hq] at h

/-- Strong subadditivity at finite cutoff, including the square-root
correction to the logarithm. The common interval must clear the cutoff. -/
theorem regulated_subadditivity (L ε x y z : ℝ) (hL : 0 ≤ L) (hε : 0 < ε)
    (hx : 0 ≤ x) (hy : 2 * ε < y) (hz : 0 ≤ z) :
    Holography.surfaceLength L y ε + Holography.surfaceLength L (x+y+z) ε ≤
      Holography.surfaceLength L (x+y) ε + Holography.surfaceLength L (y+z) ε := by
  have hxy : 2 * ε < x + y := by linarith
  have hyz : 2 * ε < y + z := by linarith
  have hxyz : 2 * ε < x + y + z := by linarith
  have hp := Holography.regFactor_pos ε y hε hy.le
  have hq := Holography.regFactor_pos ε _ hε hxyz.le
  have hr := Holography.regFactor_pos ε _ hε hxy.le
  have hs := Holography.regFactor_pos ε _ hε hyz.le
  have h := Real.log_le_log (mul_pos hp hq)
    (Holography.regFactor_span ε x y z hε hx hz hy.le)
  rw [Real.log_mul hp.ne' hq.ne', Real.log_mul hr.ne' hs.ne'] at h
  rw [Holography.surfaceLength_factor _ _ _ hε hy,
    Holography.surfaceLength_factor _ _ _ hε hxyz,
    Holography.surfaceLength_factor _ _ _ hε hxy,
    Holography.surfaceLength_factor _ _ _ hε hyz, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end FromAxioms.PhysicalInputs
