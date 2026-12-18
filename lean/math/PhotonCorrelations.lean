import math.FieldMoments
import math.MaxwellOperators
import math.PhotonGeometry

/-!
# Poincaré symmetry and locality of photon correlations

The vacuum only sees the absorption covectors on emitted modes. It
suffices to check scalar pairings there, even if the mode space contains
additional directions on which the covectors have not been compared.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory Filter Topology SpinFrame SpinPoincare FieldPolynomials

variable {D : Detector} {g : Lifted} {f k : Test}

def correlation (D : Detector) (l : List Test) : ℂ := moment D.absorb D.emit l

theorem two (D : Detector) (f k : Test) : correlation D [f,k] = D.absorb f (D.emit k) :=
  moment_two D.absorb D.emit f k

theorem wick (D : Detector) (l : List Test) :
    correlation D l = FreeField.wick (fun f k => D.absorb f (D.emit k)) l :=
  moment_wick D.absorb D.emit l

theorem odd (D : Detector) (l : List Test) (h : Odd l.length) : correlation D l = 0 :=
  odd_moment D.absorb D.emit l h

/-- Poincaré invariance at all orders is equivalent to invariance on pairs. -/
theorem invariant_iff :
    (∀ l, correlation D (l.map (D.change g)) = correlation D l) ↔
      ∀ f k, D.absorb (D.change g f) (D.emit (D.change g k)) = D.absorb f (D.emit k) :=
  moments_iff D.absorb D.emit D.absorb D.emit (D.change g)

theorem invariant (outgoing : ∀ k, D.emit (D.change g k) = D.carry g (D.emit k))
    (incoming : ∀ f v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v)
    (l : List Test) : correlation D (l.map (D.change g)) = correlation D l := by
  apply invariant_iff.mpr _ l
  intro f k
  rw [outgoing,incoming]

/-- The spin-cover action descends to spacetime, preserves separation and
leaves every ordered vacuum expectation invariant. -/
theorem poincare (tests : CovariantTests D.change)
    (pairs : ∀ g f k, D.absorb (D.change g f) (D.emit (D.change g k)) = D.absorb f (D.emit k)) :
    ∃ action : Ordinary →* (Test ≃ₗ[ℂ] Test),
      (∀ g, action (projection g) = D.change g) ∧
      (∀ a f k, separated (action a f) (action a k) ↔ separated f k) ∧
      ∀ a l, correlation D (l.map (action a)) = correlation D l := by
  obtain ⟨act,h,_⟩ := tests.descends
  refine ⟨act,h,?_,?_⟩
  · intro a f k
    obtain ⟨g,rfl⟩ := SpinPoincare.onto a
    rw [h,tests.separated_iff]
  · intro a l
    obtain ⟨g,rfl⟩ := SpinPoincare.onto a
    rw [h]
    exact invariant_iff.mpr (pairs g) l

/-- All adjacent swaps in arbitrary surroundings can be checked by one
operator commutation test, and conversely. -/
theorem swap_iff : (∀ p l : List Test,
    correlation D (p ++ f :: k :: l) = correlation D (p ++ k :: f :: l)) ↔
    Commute (strengthField D f) (strengthField D k) := by
  rw [commute_iff]
  constructor
  · intro h
    exact (two D f k).symm.trans ((h [] []).trans (two D k f))
  · intro h p l
    exact sub_eq_zero.mp ((moment_exchange D.absorb D.emit f k p l).trans
      (by rw [h,sub_self,zero_mul]))

/-- Local commutativity throughout a finite product. -/
theorem spacelike_swap {r : ℕ → Four × Four → ℂ}
    (supp : ∀ n, ∀ᵐ p, r n p ≠ 0 → occupied f p.1 ∧ occupied k p.2 ∧
      SpinStatistics.interval (p.1-p.2) ≤ 0)
    (limit : Tendsto (fun n => ∫ p, r n p) atTop
      (𝓝 (D.absorb f (D.emit k) - D.absorb k (D.emit f))))
    (sep : separated f k) (p l : List Test) :
    correlation D (p ++ f :: k :: l) = correlation D (p ++ k :: f :: l) :=
  swap_iff.mpr (locality (r := r) supp limit sep) p l

/-- Maxwell's source-free equation holds in each argument. -/
theorem divergence_zero
    (emission : ∀ b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorption : ∀ y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (hf : divergence f) (p l : List Test) : correlation D (p ++ f :: l) = 0 :=
  moment_zero D.absorb D.emit (i := f) (source_free emission absorption hf) p l

end
end Theory.MaxwellReadings
