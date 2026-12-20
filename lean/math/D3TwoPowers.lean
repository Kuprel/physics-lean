import math.D3OrderReversal
import math.FluxTwoPowers

/-!
# The exact rank range in which the two powers admit a position model

Fit the powers at charge six and charge five with the same observable
and positive measure. Require the other angular states to exist as
well and all distinct angular states to be orthogonal.
-/
namespace Theory.Giant.Sea.SmallCharge
noncomputable section
set_option autoImplicit false
open Droplet.SingleCoordinate MeasureTheory
open scoped ComplexConjugate

def Fits (N : ℕ) : Prop :=
  ∃ (μ : Measure ℂ) (c : ℂ), (∀ i, State μ i) ∧
    (∀ j k : ℕ, j ≠ k → (∫ z, conj (z^j) * z^k ∂μ) = 0) ∧
    ‖Droplet.SingleCoordinate.signal μ (N-6) 2 c 1 1‖^2 = ‖extremal N 6 2‖^2 ∧
    ‖Droplet.SingleCoordinate.signal μ (N-5) 2 c 1 1‖^2 = ‖extremal N 5 2‖^2

theorem fits_iff {N : ℕ} (h : 6 ≤ N) : Fits N ↔ N ≤ 25 := by
  constructor
  · rintro ⟨μ,c,s,_,t⟩
    by_contra b
    exact impossible (by omega : 26 ≤ N) μ c 1 1 1 1 one_ne_zero one_ne_zero
      one_ne_zero one_ne_zero (fun m _ => s m) t
  intro a
  have p : 0 < ‖extremal N 6 2‖^2 := by
    rw [squared h (by decide) le_rfl]
    exact strength_pos h (by decide) le_rfl (by decide)
  have t := Droplet.SingleCoordinate.realization (N-6) p ((reversal h).2.mpr a).le
  rw [show N-6+1 = N-5 by omega] at t
  exact t

end
end Theory.Giant.Sea.SmallCharge
