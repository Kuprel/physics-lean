import physics.Axioms
import physics.ExperimentalConditions
import physics.ScatteringReadings

/-!
# Polarization and charge balance in the same scattering experiment

Both quadratures are compared across frames before taking a soft limit.
The final test uses a particular four-leg collision. It does not assume
that such a collision can be prepared for every possible carrier.
-/
namespace Theory.CollisionReadout
open Axioms ExperimentalConditions ScatteringReadings HigherSpin Emission

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {k : Labels ι} {j : ℕ} {data : ℝ × ℝ → Data X Y} {prob : ℝ × ℝ → Readings}

omit [∀ (i : ι), CompleteSpace (X i)] [CompleteSpace Y] in
/-- Convert the measured real denominators in the reference frame to
the complex polarization convention of the soft factor. -/
theorem away (h : ScatteringFrames k j data prob) (i : ι) :
    mink ((vec ∘ k.p) i) qUp ≠ 0 := by
  rw [Function.comp_apply, ← ScalarExchange.light, Emission.dot]
  exact_mod_cast h.away i

/-- All coefficients of positive degree in the polarization shift vanish. -/
theorem moments (same : A22 prob) (h : ScatteringFrames k j data prob) :
    ∀ r : ℕ, 1 ≤ r → r ≤ j+1 →
      ∑ i, k.weights i * mink (vec (k.p i)) pol ^ (j+1-r) *
        mink (vec (k.p i)) qUp ^ (r-1) = 0 :=
  (invariant_iff (j+1) k.weights (vec ∘ k.p) qUp pol (away h)).mp
    (ScatteringReadings.invariant same h)

/-- Spin one. The charge here includes the sign of each external leg. -/
theorem charge (same : A22 prob) (h : ScatteringFrames k 0 data prob) :
    ∑ i, (k.s i : ℂ) * k.g i = 0 :=
  (spin_one_charge_conservation k.weights (vec ∘ k.p) qUp pol (away h)).mp
    (ScatteringReadings.invariant same h)

/-- The non-collinear four-leg test rules out both leading couplings at spin ≥ 3. -/
theorem decoupling {Z : Fin 4 → Type*} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace ℂ (Z i)] [∀ i, CompleteSpace (Z i)]
    {runs : ℝ × ℝ → Data Z Y} {legs : Labels (Fin 4)}
    (same : A22 prob) (h : ScatteringFrames legs j runs prob)
    {Ea Eb p θ : ℝ} {ga gb : ℂ} (ha : 0 < Ea) (hb : 0 < Eb)
    (hp : p ≠ 0) (ht : Real.sin θ ≠ 0) (hj : 3 ≤ j+1)
    (mom : vec ∘ legs.p = momenta Ea Eb p θ) (couplings : legs.weights = weights ga gb) :
    ga = 0 ∧ gb = 0 := by
  have inv := ScatteringReadings.invariant same h
  rw [mom, couplings] at inv
  exact (no_force_of_spin_three_or_more Ea Eb p θ ga gb ha hb hp ht (j+1) hj).mp inv

end Theory.CollisionReadout
