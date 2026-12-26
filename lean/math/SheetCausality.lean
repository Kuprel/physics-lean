import Mathlib
import math.Irreducible

/-!
# The part of a spacelike slice covered by a null sheet

In an adapted chart the two null coordinates are u = (t-x)/L and
v = x/L, with a positive scale L on each ray. The initial slice is
u + v = 0. The sheet runs along u = 0 from v = 0 to v = 1. Only
monotonicity of the null coordinates, the two families of null lines
and causal separation at fixed coordinates are needed. This allows
causal curves to move between transverse labels.
-/

namespace Theory.Spacelike
noncomputable section
open Set

structure Event (X : Type*) where
  label : X
  u : ℝ
  v : ℝ

structure Cones (X : Type*) where
  reach : Event X → Event X → Prop
  forward : ∀ ⦃p q⦄, reach p q → p.u ≤ q.u ∧ p.v ≤ q.v
  longitudinal : ∀ y u v u' v', u ≤ u' → v ≤ v' → reach ⟨y,u,v⟩ ⟨y,u',v'⟩
  separated : ∀ ⦃p q⦄, reach p q → p.u = q.u → p.v = q.v → p.label = q.label

variable {X : Type*}

/-- In flat null coordinates the transverse distance squared is at most Δu Δv. -/
def flatCones (X : Type*) [MetricSpace X] : Cones X where
  reach p q := p.u ≤ q.u ∧ p.v ≤ q.v ∧
    dist p.label q.label ^ 2 ≤ (q.u - p.u) * (q.v - p.v)
  forward := fun _ _ h => ⟨h.1, h.2.1⟩
  longitudinal := by
    intro y u v u' v' hu hv
    refine ⟨hu, hv, ?_⟩
    simpa using mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  separated := by
    intro p q h hu _
    have hz := h.2.2
    rw [hu, sub_self, zero_mul] at hz
    exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist p.label q.label)])

def slice (L : X → ℝ) (y : X) (x : ℝ) : Event X := ⟨y, -(x / L y), x / L y⟩
def generator (L : X → ℝ) (y : X) (t : ℝ) : Event X := ⟨y, 0, t / L y⟩

theorem shared_edge (L : X → ℝ) (y : X) : slice L y 0 = generator L y 0 := by
  simp [slice, generator]

namespace Cones

variable (C : Cones X) {L : X → ℝ} {y z : X} {x w : ℝ}

theorem spacelike (hL : ∀ y, 0 < L y) (h : C.reach (slice L y x) (slice L z w)) :
    y = z ∧ x = w := by
  obtain ⟨hu, hv⟩ := C.forward h
  have e : x / L y = w / L z := le_antisymm hv (neg_le_neg_iff.mp hu)
  have he : y = z := C.separated h (congrArg Neg.neg e) e
  subst z
  exact ⟨rfl, (div_left_inj₀ (hL y).ne').mp e⟩

def InPast (L : X → ℝ) (p : Event X) : Prop :=
  ∃ z t, t ∈ Icc 0 (L z) ∧ C.reach p (generator L z t)

theorem past_iff (hL : ∀ z, 0 < L z) :
    C.InPast L (slice L y x) ↔ x ∈ Icc 0 (L y) := by
  constructor
  · rintro ⟨z, t, ht, hr⟩
    obtain ⟨hu, hv⟩ := C.forward hr
    have h₁ : 0 ≤ x / L y := neg_nonpos.mp hu
    have h₂ : x / L y ≤ 1 := le_trans hv ((div_le_one (hL z)).mpr ht.2)
    exact ⟨by simpa using (le_div_iff₀ (hL y)).mp h₁, (div_le_one (hL y)).mp h₂⟩
  · intro hx
    exact ⟨y, x, hx, C.longitudinal y _ _ _ _ (neg_nonpos.mpr
      (div_nonneg hx.1 (hL y).le)) le_rfl⟩

theorem generator_forward (hL : 0 < L y) (h : x ≤ w) :
    C.reach (generator L y x) (generator L y w) :=
  C.longitudinal y 0 _ 0 _ le_rfl (div_le_div_of_nonneg_right h hL.le)

def Covers (L : X → ℝ) (r : X → Set ℝ) : Prop :=
  ∀ y x, x ∈ r y → C.InPast L (slice L y x)

theorem covers_slice (hL : ∀ z, 0 < L z) : C.Covers L (fun z => Icc 0 (L z)) :=
  fun _ _ hx => (C.past_iff hL).mpr hx

end Cones
end
end Theory.Spacelike
