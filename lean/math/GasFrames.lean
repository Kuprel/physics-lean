import math.GasFlux
import math.Causality

/-!
# The Boltzmann equation under causal changes of frame

Use invariant labels for the same particles and the same reversible
collision events in the two descriptions. Only their four-vectors and
the event coordinates change. The scalar distribution transforms by
composition. The coordinate theorem includes clock reciprocity.
-/
namespace Theory.GasFrames
noncomputable section
open Matrix MeasureTheory BoltzmannCollision BoltzmannCurrent GasFlux
  PremiseLinks Wigner Causality

abbrev Event := EuclideanSpace ℝ (Fin 3) × ℝ
variable {P : Type*} [MeasurableSpace P] {p : P → Four} {μ : Measure P}
  {ν : Measure (Channel P)} {L m : ℝ}

def observer (Λ : Wigner.timeKeeping) (p : P → Four) (q : P) := toMatrix Λ *ᵥ p q
def move (b : Four) (Λ : Wigner.timeKeeping) (x : Four) := b + toMatrix Λ *ᵥ x

theorem collision_in_frame (Λ : Wigner.timeKeeping) (hc : elastic p ν) :
    elastic (observer Λ p) ν := by
  filter_upwards [hc] with z hz
  simp only [observer, ← mulVec_add, hz]

omit [MeasurableSpace P] in
theorem shell_in_frame (Λ : Wigner.timeKeeping) (hs : shell p m) :
    shell (observer Λ p) m := fun q =>
  ((isFrame_toMatrix Λ).interval_mulVec _).trans (hs q)

private theorem directional {F : Four → ℝ} {x : Four}
    (h : DifferentiableAt ℝ F x) (v : Four) :
    deriv (fun t : ℝ => F (x + t • v)) 0 = fderiv ℝ F x v := by
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hh : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by simpa using h.hasFDerivAt
  exact (hh.comp_hasDerivAt 0 ht).deriv

private theorem components (v : Four) : ∑ i, v i • (Pi.single i 1 : Four) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

omit [MeasurableSpace P] in
theorem stream (Λ : Wigner.timeKeeping) (b x : Four) (f : Four → P → ℝ)
    (hf : ∀ q, DifferentiableAt ℝ (fun y => f y q) (move b Λ x)) :
    streaming p (f ∘ move b Λ) x = streaming (observer Λ p) f (move b Λ x) := by
  funext q
  let D := fderiv ℝ (fun y => f y q) (move b Λ x)
  have ha (i : Fin 4) :
      deriv (fun t => line (f ∘ move b Λ) x i t q) 0 =
        D (toMatrix Λ *ᵥ Pi.single i 1) := by
    have hl : (fun t => line (f ∘ move b Λ) x i t q) =
        (fun t : ℝ => f (move b Λ x + t • (toMatrix Λ *ᵥ Pi.single i 1)) q) := by
      funext t
      simp only [line, Function.comp_apply, move, mulVec_add, mulVec_smul, add_assoc]
    rw [hl]
    exact directional (hf q) _
  have hb (i : Fin 4) :
      deriv (fun t => line f (move b Λ x) i t q) 0 = D (Pi.single i 1) :=
    directional (hf q) _
  simp only [streaming, ha, hb, ← smul_eq_mul, ← map_smul, ← map_sum, ← mulVec_smul,
    ← Matrix.mulVec_sum, components]
  rfl

theorem kinetic_equation (Λ : Wigner.timeKeeping) (b x : Four) (f : Four → P → ℝ)
    (hf : ∀ q, DifferentiableAt ℝ (fun y => f y q) (move b Λ x))
    (he : equation μ ν p (f ∘ move b Λ) x) :
    equation μ ν (observer Λ p) f (move b Λ x) := by
  unfold equation tested at he ⊢
  rw [stream Λ b x f hf] at he
  exact he
end
end Theory.GasFrames

namespace Theory.GasFrames
noncomputable section
open Matrix MeasureTheory BoltzmannCollision BoltzmannCurrent GasFlux
  PremiseLinks Wigner Causality

variable {P : Type*} [MeasurableSpace P] {p : P → Four} {μ : Measure P}
  {ν : Measure (Channel P)} {L m : ℝ}

omit [MeasurableSpace P] in
theorem floor_in_frame (Λ : Wigner.timeKeeping) (hs : shell p m)
    (floor : EnergyFloor (levels p) L) : EnergyFloor (levels (observer Λ p)) 0 := by
  rintro _ ⟨q,n,rfl⟩
  apply mul_nonneg (Nat.cast_nonneg _)
  rcases (future floor q).eq_or_lt with hz | hp
  · have h := hs q
    unfold Wigner.interval at h
    rw [← hz] at h
    have hzero : p q = 0 := by
      funext i
      fin_cases i
      · exact hz.symm
      · change p q 1 = (0 : ℝ)
        nlinarith [sq_nonneg (p q 2), sq_nonneg (p q 3), sq_nonneg m]
      · change p q 2 = (0 : ℝ)
        nlinarith [sq_nonneg (p q 1), sq_nonneg (p q 3), sq_nonneg m]
      · change p q 3 = (0 : ℝ)
        nlinarith [sq_nonneg (p q 1), sq_nonneg (p q 2), sq_nonneg (p q 3), sq_nonneg m]
    simp [observer, hzero]
  · exact ((isFrame_toMatrix Λ).forward (toMatrix_time Λ) _
      ((hs q).trans_le (neg_nonpos.mpr (sq_nonneg m))) hp).le

/-- The observed gas has future-directed momenta, conserves four-momentum
in its collisions, and satisfies the H theorem. One frame matrix handles
all events, distributions and observers' momentum labels. -/
theorem gas_in_frame {c : ℝ} {G : Subgroup (Equiv.Perm Event)}
    (frames : Causality.Relativity c G) {r : Equiv.Perm Event} (hr : r ∈ G)
    (floor : EnergyFloor (levels p) L) (hs : shell p m) (hc : elastic p ν) (μ : Measure P) :
    let b := toCoords (stretch c (r 0))
    ∃ Λ : Wigner.timeKeeping,
      (∀ z, toCoords (stretch c (r z)) = move b Λ (toCoords (stretch c z))) ∧
      EnergyFloor (levels (observer Λ p)) 0 ∧
      (∀ q, 0 ≤ weight (observer Λ p) q) ∧
      (∀ f i, collision ν f (fun q => observer Λ p q i) = 0) ∧
      ∀ (x : Four) (f : Four → P → ℝ),
        (∀ q, 0 < f (move b Λ x) q) →
        (∀ q, DifferentiableAt ℝ (fun y => f y q) (move b Λ x)) →
        (∀ i, Regular μ (fun q => observer Λ p q i) (line f (move b Λ x) i) 0) →
        Integrable (production (f (move b Λ x))) ν →
        equation μ ν p (f ∘ move b Λ) x →
        0 ≤ divergence (current μ (observer Λ p) f) (move b Λ x) := by
  intro b
  obtain ⟨Λ, hΛ⟩ := poincare_3d frames hr
  have hf := floor_in_frame Λ hs floor
  refine ⟨Λ, hΛ, hf, incoming hf (shell_in_frame Λ hs),
    momentum (collision_in_frame Λ hc), ?_⟩
  intro x f hp hd hreg hi he
  exact (h_theorem hp hreg hi (kinetic_equation Λ b x f hd he _)).1
end
end Theory.GasFrames
