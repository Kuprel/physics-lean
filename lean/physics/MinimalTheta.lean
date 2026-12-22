import math.MinimalThetaLine
import physics.UnsolvedTargets

/-!
# Minimal theta functions V: a witness for the U30 predicate

`UnsolvedTargets.selfDualScalarMaximum S` asks for a function `d` such that `d(τ)` is the least
element of `S τ` at the hexagonal point `corner = 1/2 + i√3/2` and at every point `τ` of the chamber
`0 < Im τ`, `0 ≤ Re τ ≤ 1/2`, `|τ| ≥ 1`, and such that `d(τ) < d(corner)` for every other point of
the chamber. This file shows that the predicate is satisfiable by a natural modular-invariant
function: take `S τ = {-Θ(τ)}`, where

  `Θ(τ) = ∑_{(m,n) ∈ ℤ²} exp(-π |m + nτ|² / Im τ)`

is the theta function at `α = 1` of the lattice `ℤ + τℤ` rescaled to covolume one (`theta`). It
is invariant under the modular group: `thetaXY_add_one` and `thetaXY_S` prove invariance under its
generators `τ ↦ τ + 1` and `τ ↦ -1/τ` (in real coordinates).

Because each `S τ` is a single number, the least-element conditions hold automatically, and the
content of the witness is exactly the strict inequality `Θ(corner) < Θ(τ)` for every other point
`τ` of the chamber. That inequality is Montgomery's theorem at `α = 1` (H. L. Montgomery,
*Minimal theta functions*, Glasgow Math. J. 30 (1988) 75–85): on the chamber, `Θ` has its unique
minimum at the hexagonal point (`theta_corner_lt`). Montgomery proved it for every `α > 0`; only
`α = 1` is formalized here, by an elementary route described in `MinimalThetaSlope` and
`MinimalThetaLine`. The proof is assembled in the files `MinimalThetaSeries`,
`MinimalThetaModular`, `MinimalThetaSlope` and `MinimalThetaLine`; it uses no hypotheses beyond the
chamber conditions.

This is a witness that the U30 predicate is satisfiable by a natural modular-invariant function.
It says nothing about the spectrum of N = 4 Yang–Mills theory, about scaling dimensions, or about
whether any physical quantity is maximized at the self-dual point.
-/

namespace Theory.MinimalTheta
noncomputable section
set_option autoImplicit false

/-- **Montgomery's theorem at `α = 1`** on the chamber of `UnsolvedTargets`: for `τ` in the
chamber with `τ ≠ 1/2 + i√3/2`, `Θ(1/2 + i√3/2) < Θ(τ)`. -/
theorem theta_corner_lt {τ : ℂ} (hτ : UnsolvedTargets.AdSCharges.chamber τ)
    (hne : τ ≠ UnsolvedTargets.AdSCharges.corner) :
    theta UnsolvedTargets.AdSCharges.corner < theta τ := by
  obtain ⟨him, hre0, hre1, hnorm⟩ := hτ
  exact theta_hex_lt him hre0 hre1 hnorm hne

/-- **Witness for the U30 predicate**: `selfDualScalarMaximum` holds for `S τ = {-Θ(τ)}`, with
`d τ = -Θ(τ)`. The strict inequality is `theta_corner_lt`. This shows that the U30 predicate is
satisfiable by a natural modular-invariant function; it says nothing about N = 4 Yang–Mills
spectra. -/
theorem selfDualScalarMaximum_theta :
    UnsolvedTargets.selfDualScalarMaximum (fun τ => {-(theta τ)}) := by
  unfold UnsolvedTargets.selfDualScalarMaximum
  exact ⟨fun τ => -(theta τ), isLeast_singleton,
    fun τ hτ => ⟨isLeast_singleton, fun hne => neg_lt_neg (theta_corner_lt hτ hne)⟩⟩

end
end Theory.MinimalTheta
