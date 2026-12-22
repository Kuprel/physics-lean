import physics.MinimalTheta

/-!
# Checks for the minimal theta function at `α = 1`

`Θ(τ) = ∑_{(m,n)} exp(-π |m + nτ|² / Im τ)` has a Poisson form and is invariant under the modular
group. At every height `y ≥ 1/2` it is smaller on the line `Re τ = 1/2` than at any other
`0 ≤ Re τ < 1/2`; on that line it is smallest at the hexagonal height `√3/2` among heights
`y ≥ 1/2`. Hence its unique minimum over the chamber is at `1/2 + i√3/2` (Montgomery 1988, here
only at `α = 1`). The last fact gives a witness that the U30 predicate
`UnsolvedTargets.selfDualScalarMaximum` is satisfiable by a natural modular-invariant function; it
says nothing about N = 4 Yang–Mills spectra.
-/
open Real

/-- The definition, restated. -/
example (τ : ℂ) : Theory.MinimalTheta.theta τ =
    ∑' p : ℤ × ℤ, Real.exp (-π * ‖(p.1 : ℂ) + p.2 * τ‖ ^ 2 / τ.im) := rfl

/-- Poisson form. -/
example {τ : ℂ} (hτ : 0 < τ.im) : Theory.MinimalTheta.theta τ = √τ.im *
    ∑' p : ℤ × ℤ, Real.exp (-π * τ.im * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
      Real.cos (2 * π * p.1 * p.2 * τ.re) :=
  Theory.MinimalTheta.theta_eq hτ

/-- Modular invariance in real coordinates. -/
example (x y : ℝ) : Theory.MinimalTheta.thetaXY (x + 1) y = Theory.MinimalTheta.thetaXY x y :=
  Theory.MinimalTheta.thetaXY_add_one x y

example (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Theory.MinimalTheta.thetaXY (-x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) =
      Theory.MinimalTheta.thetaXY x y :=
  Theory.MinimalTheta.thetaXY_S x hy

/-- The line `x = 1/2` beats every `0 ≤ x < 1/2` at heights `y ≥ 1/2`. -/
example {x y : ℝ} (hy : 1 / 2 ≤ y) (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    Theory.MinimalTheta.thetaXY (1 / 2) y < Theory.MinimalTheta.thetaXY x y :=
  Theory.MinimalTheta.thetaXY_half_lt hy hx0 hx1

/-- On the line `x = 1/2`, the hexagonal height is the strict minimum for `y ≥ 1/2`. -/
example {y : ℝ} (hy : 1 / 2 ≤ y) (hne : y ≠ √3 / 2) :
    Theory.MinimalTheta.thetaXY (1 / 2) (√3 / 2) < Theory.MinimalTheta.thetaXY (1 / 2) y :=
  Theory.MinimalTheta.thetaXY_corner_lt_line hy hne

/-- Montgomery's theorem at `α = 1` on the chamber, explicit form. -/
example {τ : ℂ} (him : 0 < τ.im) (hre0 : 0 ≤ τ.re) (hre1 : τ.re ≤ 1 / 2) (hnorm : 1 ≤ ‖τ‖)
    (hne : τ ≠ ⟨1 / 2, √3 / 2⟩) :
    Theory.MinimalTheta.theta ⟨1 / 2, √3 / 2⟩ < Theory.MinimalTheta.theta τ :=
  Theory.MinimalTheta.theta_hex_lt him hre0 hre1 hnorm hne

/-- The corner and the chamber of `UnsolvedTargets` are the ones used above. -/
example : UnsolvedTargets.AdSCharges.corner = ⟨1 / 2, √3 / 2⟩ := rfl

example (τ : ℂ) : UnsolvedTargets.AdSCharges.chamber τ ↔
    (0 < τ.im ∧ 0 ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ 1 ≤ ‖τ‖) := Iff.rfl

/-- The same statement with the chamber and corner of `UnsolvedTargets`. -/
example {τ : ℂ} (hτ : UnsolvedTargets.AdSCharges.chamber τ)
    (hne : τ ≠ UnsolvedTargets.AdSCharges.corner) :
    Theory.MinimalTheta.theta UnsolvedTargets.AdSCharges.corner < Theory.MinimalTheta.theta τ :=
  Theory.MinimalTheta.theta_corner_lt hτ hne

/-- The witness for the U30 predicate. -/
example : UnsolvedTargets.selfDualScalarMaximum (fun τ => {-(Theory.MinimalTheta.theta τ)}) :=
  Theory.MinimalTheta.selfDualScalarMaximum_theta

#print axioms Theory.MinimalTheta.theta_eq
#print axioms Theory.MinimalTheta.thetaXY_add_one
#print axioms Theory.MinimalTheta.thetaXY_S
#print axioms Theory.MinimalTheta.thetaXY_half_lt
#print axioms Theory.MinimalTheta.thetaXY_corner_lt_line
#print axioms Theory.MinimalTheta.theta_hex_lt
#print axioms Theory.MinimalTheta.theta_corner_lt
#print axioms Theory.MinimalTheta.selfDualScalarMaximum_theta
