import math.WilsonBendLevel
import math.WilsonBumpEffect
/-!
# A change near one site, in the normalised norms

Let u, v, w be three fields of unitary matrices which differ only on the links near a site p. The statement
`Lump A p u v w K r n ρ s` says that v - u and w - u are the multiples r K and -r K of one skew matrix K up to an error ρ,
and that v + w - 2u is (r K)² up to an error s. The sizes n, ρ and s are functions of the level q of the norm. The errors
are sums over all links near p. The old module `WilsonBump` contains the same for the Frobenius norm. The sets `near A p`,
the sums `coarse`, the factor `ratio A m` and the sites `home m j p` are those of the old modules.

`ruffle` measures how far a field τ is from a flat field near p, and how far u, v, w are from τ. `unrest` is the same for the
lines of level i. `rests` and `seconds` are the bounds for ρ and s at all levels, defined by the recursion of `advance`.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- Three fields which differ near the site p. -/
structure Lump (A : Finset Axis) (p : Axis → ℤ) (u v w : Cell → Uni N) (K : Matrix N N ℂ)
    (r : Cell → ℝ) (n ρ s : ℕ → ℝ) : Prop where
  skew : Kᴴ = -K
  out : ∀ e, e.2 ∈ A → e ∉ near A p → v e = u e ∧ w e = u e ∧ r e = 0
  first : ∀ q, ∑ e ∈ near A p, |r e| * level q K ≤ n q
  rest : ∀ q, ∑ e ∈ near A p, (level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) +
    level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K)) ≤ ρ q
  second : ∀ q, ∑ e ∈ near A p, level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) -
    (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)) ≤ s q

/-- The distance of τ from a flat field and the distances of u, v, w from τ near p, in the norm of level q. -/
def ruffle (q : ℕ) (A : Finset Axis) (R : ℕ) (p : Axis → ℤ) (τ u v w : Cell → Uni N) : ℝ :=
  ∑ z ∈ brick A R, (∑ c ∈ A, ∑ c' ∈ A, curl q τ (p + z) c c' + ∑ c ∈ A,
    (level q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
      level q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
        level q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))))

/-- The distance of the lines of level i near the site p from a flat field, in the norm of level q. -/
def unrest (A : Finset Axis) (m : ℕ) (p : Axis → ℤ) (τ u v w : Cell → Uni N) (i q : ℕ) : ℝ :=
  ruffle q A (9*m+4) (home m i p) (knits A m i τ) (follow A m u τ i) (follow A m v τ i) (follow A m w τ i)

end

/-! ## The recursion for the errors -/

/-- The error of the first differences at the level j, in the norm of level q. Here a q is the size of the first change and
ζ i q the distance from a flat field at the level i. -/
def rests (θ C : ℝ) (a : ℕ → ℝ) (ζ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, q => a (q+1)^2
  | j+1, q => θ * rests θ C a ζ j q + C * (ζ j (q+1) * (θ^j * a (q+1) + rests θ C a ζ j (q+1)))

/-- The error of the second differences. -/
def seconds (θ C : ℝ) (a : ℕ → ℝ) (ζ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, q => a (q+2)^4
  | j+1, q => θ * seconds θ C a ζ j q + C * (ζ j (q+1) * seconds θ C a ζ j (q+1) +
      ζ j (q+2) * (θ^j * a (q+2) + rests θ C a ζ j (q+2))^2 +
        (θ^j * a (q+1) + rests θ C a ζ j (q+1)) * rests θ C a ζ j (q+1))

end
end Theory.WilsonLump
