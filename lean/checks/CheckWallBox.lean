import checks.CheckWallResolution
import math.WallSurvey

/-!
# One rational calculation tests every placement on a Wilson box

Inputs can be chosen on one common grid. Any sufficiently resolved
input works. The gap between the accept and reject thresholds permits
a decision even when an exact score equals either threshold.
-/
namespace WilsonPublicCheck.WallResolution
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set TopologicalSpace Filter
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallSearch WallSurvey
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} {Y : Type} [Fintype Y] {n : ℕ}

def prepared (β ε : ℝ) (S : Y → Set (Link l))
    (F : C(Configuration g l,ℂ)) (f : Y → C(Configuration g l,ℂ))
    (M δ : ℚ) (a : Y → Data n) :=
  Certified S f (density (action g l β)) (reference ε F)
    (denseSeq (Configuration g l)) M δ a

def detected (β ε : ℝ) (S : Y → Set (Link l))
    (F : C(Configuration g l,ℂ)) (f : Y → C(Configuration g l,ℂ)) :=
  ∃ M δ : ℚ, ∃ n : ℕ, ∃ a : Y → Data n, prepared β ε S F f M δ a ∧ hit M δ a = true

def forced (β ε : ℝ) (S : Y → Set (Link l))
    (F : C(Configuration g l,ℂ)) (f : Y → C(Configuration g l,ℂ)) :=
  ∀ M δ : ℚ, ∀ n : ℕ, ∀ a : Y → Data n, prepared β ε S F f M δ a → hit M δ a = true

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β ε : ℝ)
    (S : Y → Set (Link l)) (F : C(Configuration g l,ℂ)) (f : Y → C(Configuration g l,ℂ))

theorem available (p : 0 < ε * reflect (wilsonLaw g l β ν) (reversal g l) F F) :
    ∃ M δ : ℚ, ∀ᶠ n : ℕ in atTop, ∃ a : Y → Data n, prepared β ε S F f M δ a := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  rw [← reference_mean ν β ε F] at p
  exact existence (productLaw l ν) (density_pos _) (denseRange_denseSeq _) S f p

theorem forced_detected (p : 0 < ε * reflect (wilsonLaw g l β ν) (reversal g l) F F)
    (h : forced β ε S F f) : detected β ε S F f := by
  obtain ⟨M,δ,q⟩ := available ν β ε S F f p
  obtain ⟨n,a,r⟩ := q.exists
  exact ⟨M,δ,n,a,r,h M δ n a r⟩

def value (A : Set (Link l)) (z : C(Configuration g l,ℂ)) :=
  wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) Aᶜ z +
      ‖∫ x, z x ∂wilsonLaw g l β ν‖^2

theorem bounds :
    let W := ε * reflect (wilsonLaw g l β ν) (reversal g l) F F
    let Q := fun y => value ν β (S y) (f y)
    (detected β ε S F f → ∃ y, W < Q y) ∧
    ((∃ y, 2*W ≤ Q y) → forced β ε S F f) := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  dsimp only
  rw [← reference_mean ν β ε F]
  simp only [value,law_eq]
  constructor
  · rintro ⟨M,δ,n,a,c,h⟩
    exact (result (productLaw l ν) (density_pos _) c).1 h
  rintro ⟨y,h⟩ M δ n a c
  by_contra! k
  exact (not_lt.mpr h) ((result (productLaw l ν) (density_pos _) c).2
    (Bool.eq_false_iff.mpr k) y)

end
end WilsonPublicCheck.WallResolution

#print axioms WilsonPublicCheck.WallResolution.prepared
#print axioms WilsonPublicCheck.WallResolution.detected
#print axioms WilsonPublicCheck.WallResolution.forced
#print axioms WilsonPublicCheck.WallResolution.available
#print axioms WilsonPublicCheck.WallResolution.forced_detected
#print axioms WilsonPublicCheck.WallResolution.value
#print axioms WilsonPublicCheck.WallResolution.bounds
