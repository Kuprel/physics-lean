import FromAxioms.AntiDeSitter
import FromAxioms.Unruh

/-!
# Schwarzschild's black hole

Einstein's equation in empty space has a solution in which a mass `M` sits inside a horizon of
radius `2 G M` (Schwarzschild, 1916). This file checks it with the curvature of
`Curvature.lean`. Units have `c = 1`. Write `m = G M`, `u = 1/r` and `f = 1 - 2m/r`. In the
coordinates `(t, r, θ, φ)` the line element is

    -f dt² + dr²/f + r² (dθ² + sin² θ dφ²).

## The calculation

As in `BTZ.lean`, functions are elements of a commutative algebra with four derivations. The
structure `Chart` lists the rules the coordinate functions obey: `r u = 1`, `sin θ` times
`1/sin θ` is one, the mass is constant, `r` grows at unit rate along `r`, and `sin θ` and
`cos θ` change along `θ` as they should. Schwarzschild's coordinates also need an inverse of
`f`, which exists away from the horizon.

* `levi_civita`: the Christoffel symbols listed in `connection` are those of the metric.
* `curvature_eq`: every component of the Riemann tensor. In each coordinate plane it has the
  form found in a space of constant curvature, with the number `2m/r³` for the planes `t r`
  and `θ φ` and `-m/r³` for the four others (`sectional`).
* `ricci_flat` and `einstein_vacuum`: the Ricci tensor and Einstein's tensor vanish. This is
  Einstein's equation with no matter and no cosmological constant. `radial_tide`: the
  component `R^t_{rtr} = 2m/(r³ f)`, and `smooth_not_flat`: on the smooth outer region it is
  nowhere zero when `G M > 0`, so the solution is not flat space.

## Ingoing coordinates and the inside

With the advanced time `v = t + r*`, where `dr* = dr/f` (`tortoise_deriv`), the line element
becomes `-f dv² + 2 dv dr + r² (dθ² + sin² θ dφ²)`. Its inverse needs no `1/f`, so this chart
runs through the horizon.

* `ingoing_pullback`: where `f ≠ 0`, the change `dv = dt + dr/f` turns it into the metric
  above.
* `ingoing_ricci_flat`: the vacuum equation holds in this chart, with no condition on `f`.
* `trapped`: where `0 < r < 2m`, the radius decreases along every future causal vector.
* `no_escape`: a curve whose velocity is future causal, which starts inside `r = 2m` and stays
  at `r > 0`, keeps a strictly decreasing radius and never reaches `r = 2m`. So no signal sent
  from inside reaches the horizon or the outside.

Which half of each light cone is the future is fixed by `future`, the sum of the two radial
light directions. It is timelike at every radius (`future_timelike`). Outside the horizon it
lies in the same half of the cone as the time direction of an observer who hovers at fixed
`r` (`future_agrees`).

## Smooth functions

`smooth_ricci` and `smooth_einstein` give the solution on smooth functions on `ℝ⁴`, using
`r = 2m + e^ρ` and `θ = 2 arctan e^ψ`. These cover the outer region `r > 2m`, `0 < θ < π`,
each point once (`radius_bij`, `polar_bij`, `polar_mem`). The four derivations commute
(`frame_commuting`) and are the derivatives along `t`, `r`, `θ`, `φ` (`frame_chartCoord`).
The functions used for `sin θ` and `cos θ` are the sine and cosine of that angle (`sine_eq`,
`cosine_eq`). `ingoing_smooth_ricci` does the same in ingoing coordinates with `r = e^ρ`,
which covers every radius `r > 0`, the horizon and the inside included.

## The horizon

* `lapse_eq_zero_iff`: `f` vanishes exactly at `r = 2 G M`. `lapse_pos`, `lapse_neg`: it is
  positive outside and negative inside.
* `sphere_area` and `horizon_area`: the sphere at radius `ρ` has area `4 π ρ²`, computed from
  the angular block of the metric. At `ρ = 2 G M` this is `Scales.area G 1 M`, the area used
  by `AreaCapacity`.
* `surface_gravity`: on the horizon the generator `∂_v` is carried into itself at the rate
  `1/(4 G M)`, the surface gravity that `Unruh.lean` uses for Hawking's temperature.

## What is not here

Each statement is about coordinate patches. The angle `φ` runs over the real line, a cover of
the circle, and the poles `θ = 0, π` are left out. That the two charts describe one spacetime
is shown through the change of the metric under `dv = dt + dr/f`, not as a theorem about
manifolds. The singularity at `r = 0` is not part of the spacetime: `no_escape` assumes that
the curve stays at `r > 0`. Uniqueness of the solution (Birkhoff's theorem), its global
structure, and the definition of the event horizon through future null infinity are not
treated. What is proved is the local statement that the region `r < 2m` traps every future
causal curve.
-/

namespace FromAxioms.Schwarzschild

open Matrix hiding scalar
open FromAxioms.Curvature

/-! ## Contracting a curvature of sectional form -/

section Contraction

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
variable (g : Matrix (Fin n) (Fin n) A)

/-- Suppose every curvature component has the constant-curvature form, but with a number
`K c d` that may depend on the pair of directions. Then the Ricci tensor is the metric times
the sum of the column of `K`, without its diagonal entry. -/
theorem ricci_of_sectional (K : Matrix (Fin n) (Fin n) A)
    (h : ∀ a b c d, curvature δ Γ c d a b =
      K c d * ((if a = c then g d b else 0) - (if a = d then g c b else 0))) (b d : Fin n) :
    ricci δ Γ b d = (∑ a, K a d - K d d) * g d b := by
  simp only [ricci, h, if_true, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_mul, sub_mul]

/-- One entry of the curvature, written out. -/
theorem curvature_apply (c d a b : Fin n) :
    curvature δ Γ c d a b = δ c (Γ d a b) - δ d (Γ c a b) +
      ∑ e, (Γ c a e * Γ d e b - Γ d a e * Γ c e b) := by
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, dMat_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]
  ring

end Contraction

/-- The derivative of an inverse: if `x y = 1` then `D y = -y² D x`. -/
theorem deriv_inv {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A) {x y : A}
    (h : x * y = 1) : D y = -(y ^ 2 * D x) := by
  have h1 := congrArg D h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
  linear_combination y * h1 - D y * h

/-- A derivation kills the number two. -/
theorem deriv_two {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A) :
    D (2 : A) = 0 := by
  simpa using D.map_natCast 2

/-! ## The objects shared by both coordinate systems -/

section Shared

variable {A : Type*} [CommRing A] (m r u s co csc : A)

/-- The lapse `f = 1 - 2m/r`, written with `u = 1/r`. Here `m = G M` with `c = 1`. -/
def lapse : A := 1 - 2 * m * u

/-- The sectional curvatures of the six coordinate planes: `2m/r³` for the planes `t r` and
`θ φ`, and `-m/r³` for the four mixed planes. -/
def sectional : Matrix (Fin 4) (Fin 4) A :=
  (m * u ^ 3) • !![0, 2, -1, -1; 2, 0, -1, -1; -1, -1, 0, 2; -1, -1, 2, 0]

/-- The round sphere of radius `r`, in the angles `θ` and `φ`. Here `s` stands for
`sin θ`. -/
def sphereBlock : Matrix (Fin 2) (Fin 2) A :=
  !![r ^ 2, 0; 0, r ^ 2 * s ^ 2]

theorem sectional_symm (c d : Fin 4) : sectional m u c d = sectional m u d c := by
  fin_cases c <;> fin_cases d <;> simp [sectional]

/-- Each column of the sectional curvatures sums to zero. -/
theorem sectional_column (d : Fin 4) : ∑ a, sectional m u a d - sectional m u d d = 0 := by
  fin_cases d <;> simp [sectional, Fin.sum_univ_four] <;> ring

variable [Algebra ℝ A] (δ : Fin 4 → Derivation ℝ A A)

/-- The data of the coordinate calculation. The derivatives `δ 0`, `δ 1`, `δ 2`, `δ 3` are
those along the time coordinate, `r`, `θ` and `φ`. Here `u` stands for `1/r`, `s` for
`sin θ`, `co` for `cos θ` and `csc` for `1/sin θ`. The derivatives of `u` and `csc` follow
from these rules. -/
structure Chart : Prop where
  radius_unit : r * u = 1
  sine_unit : s * csc = 1
  mass : ∀ i, δ i m = 0
  radius : ∀ i, δ i r = if i = 1 then 1 else 0
  sine : ∀ i, δ i s = if i = 2 then co else 0
  cosine : ∀ i, δ i co = if i = 2 then -s else 0

namespace Chart

variable {m r u s co csc δ}

theorem reciprocal (H : Chart m r u s co csc δ) (i : Fin 4) :
    δ i u = if i = 1 then -u ^ 2 else 0 := by
  rw [deriv_inv (δ i) H.radius_unit, H.radius]
  split_ifs <;> ring

theorem lapse_deriv (H : Chart m r u s co csc δ) (i : Fin 4) :
    δ i (lapse m u) = if i = 1 then 2 * m * u ^ 2 else 0 := by
  simp only [lapse, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
    deriv_two, H.mass, H.reciprocal]
  split_ifs <;> ring

theorem lapse_inv (H : Chart m r u s co csc δ) {fi : A} (hf : lapse m u * fi = 1) (i : Fin 4) :
    δ i fi = if i = 1 then -(2 * m * u ^ 2 * fi ^ 2) else 0 := by
  rw [deriv_inv (δ i) hf, H.lapse_deriv]
  split_ifs <;> ring

theorem cosecant (H : Chart m r u s co csc δ) (i : Fin 4) :
    δ i csc = if i = 2 then -(co * csc ^ 2) else 0 := by
  rw [deriv_inv (δ i) H.sine_unit, H.sine]
  split_ifs <;> ring

end Chart

end Shared

/-! ## Schwarzschild's coordinates -/

section Coordinates

variable {A : Type*} [CommRing A] (m r u fi s co csc : A)

/-- The metric `diag(-f, 1/f, r², r² sin² θ)` in the coordinates `(t, r, θ, φ)`. Here `fi`
stands for `1/f`. -/
def metric : Matrix (Fin 4) (Fin 4) A :=
  !![-lapse m u, 0, 0, 0; 0, fi, 0, 0; 0, 0, r ^ 2, 0; 0, 0, 0, r ^ 2 * s ^ 2]

/-- The inverse metric. -/
def inverse : Matrix (Fin 4) (Fin 4) A :=
  !![-fi, 0, 0, 0; 0, lapse m u, 0, 0; 0, 0, u ^ 2, 0; 0, 0, 0, u ^ 2 * csc ^ 2]

/-- The Christoffel symbols. Entry `a b` of matrix `c` is the symbol with upper index `a`
and lower indices `c`, `b`. -/
def connection : Fin 4 → Matrix (Fin 4) (Fin 4) A :=
  ![!![0, m * u ^ 2 * fi, 0, 0; m * u ^ 2 * lapse m u, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![m * u ^ 2 * fi, 0, 0, 0; 0, -(m * u ^ 2 * fi), 0, 0; 0, 0, u, 0; 0, 0, 0, u],
    !![0, 0, 0, 0; 0, 0, -(r * lapse m u), 0; 0, u, 0, 0; 0, 0, 0, co * csc],
    !![0, 0, 0, 0; 0, 0, 0, -(r * lapse m u * s ^ 2); 0, 0, 0, -(s * co); 0, u, co * csc, 0]]

theorem metric_symm : (metric m r u fi s)ᵀ = metric m r u fi s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric]

theorem metric_inverse (hu : r * u = 1) (hf : lapse m u * fi = 1) (hs : s * csc = 1) :
    metric m r u fi s * inverse m u fi csc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverse, Matrix.mul_apply, Fin.sum_univ_four] <;> grind

theorem torsion_free : TorsionFree (connection m r u fi s co csc) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [connection]

/-- The block of the metric along `θ` and `φ` is the round sphere of radius `r`. -/
theorem metric_sphere : (metric m r u fi s).submatrix ![2, 3] ![2, 3] = sphereBlock r s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric, sphereBlock]

variable [Algebra ℝ A] (δ : Fin 4 → Derivation ℝ A A)

theorem compatible (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) :
    Compatible δ (connection m r u fi s co csc) (metric m r u fi s) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  have hl : lapse m u = 1 - 2 * m * u := rfl
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [connection, metric, Matrix.mul_apply, Fin.sum_univ_four, Derivation.leibniz,
      Derivation.leibniz_pow, H.radius, H.sine, H.lapse_deriv, H.lapse_inv hf] <;> grind

theorem levi_civita (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) :
    leviCivita δ (metric m r u fi s) (inverse m u fi csc) = connection m r u fi s co csc := by
  funext c
  exact (leviCivita_unique δ _ _ _ (metric_symm m r u fi s)
    (metric_inverse m r u fi s csc H.radius_unit hf H.sine_unit)
    (torsion_free m r u fi s co csc) (compatible m r u fi s co csc δ H hf) c).symm

/-- The curvature of each coordinate plane `c < d`, computed entry by entry. -/
theorem curvature_plane (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1)
    (c d : Fin 4) (hcd : c < d) (a b : Fin 4) :
    curvature δ (connection m r u fi s co csc) c d a b =
      sectional m u c d * ((if a = c then metric m r u fi s d b else 0) -
        (if a = d then metric m r u fi s c b else 0)) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  have hl : lapse m u = 1 - 2 * m * u := rfl
  rw [curvature_apply, Fin.sum_univ_four]
  fin_cases c <;> fin_cases d <;> (try simp at hcd) <;> fin_cases a <;> fin_cases b <;>
    simp [connection, metric, sectional, Derivation.leibniz, Derivation.leibniz_pow, H.mass,
      H.radius, H.sine, H.cosine, H.reciprocal, H.lapse_deriv, H.lapse_inv hf,
      H.cosecant] <;>
    grind

/-- **Every component of the Riemann tensor.** In each coordinate plane it has the form of
constant curvature, with the sectional curvature of that plane. -/
theorem curvature_eq (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) (a b c d : Fin 4) :
    curvature δ (leviCivita δ (metric m r u fi s) (inverse m u fi csc)) c d a b =
      sectional m u c d * ((if a = c then metric m r u fi s d b else 0) -
        (if a = d then metric m r u fi s c b else 0)) := by
  rw [levi_civita m r u fi s co csc δ H hf]
  rcases lt_trichotomy c d with h | rfl | h
  · exact curvature_plane m r u fi s co csc δ H hf c d h a b
  · rw [curvature_self, Matrix.zero_apply, sub_self, mul_zero]
  · rw [curvature_antisymm, Matrix.neg_apply,
      curvature_plane m r u fi s co csc δ H hf d c h a b, sectional_symm]
    ring

/-- **The vacuum equation.** The Ricci tensor of the metric vanishes. -/
theorem ricci_flat (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) :
    ricci δ (leviCivita δ (metric m r u fi s) (inverse m u fi csc)) = 0 := by
  ext b d
  rw [ricci_of_sectional δ _ _ (sectional m u) (curvature_eq m r u fi s co csc δ H hf) b d,
    sectional_column, zero_mul, Matrix.zero_apply]

/-- Einstein's tensor vanishes, with no cosmological constant. -/
theorem einstein_vacuum (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) :
    einstein δ (leviCivita δ (metric m r u fi s) (inverse m u fi csc)) (metric m r u fi s)
      (inverse m u fi csc) = 0 := by
  have h := AntiDeSitter.vacuum_of_ricci δ _ _ _ 0 0 (metric_symm m r u fi s)
    (metric_inverse m r u fi s csc H.radius_unit hf H.sine_unit)
    (by rw [ricci_flat m r u fi s co csc δ H hf, zero_smul]) (by ring)
  rwa [zero_smul, add_zero] at h

/-- The tidal stretching along the radius: the component `R^t_{rtr} = 2m/(r³ f)`. Over a
general ring this element could still be zero; `smooth_not_flat` shows that for the real
solution it is nonzero at every point when `G M > 0`. -/
theorem radial_tide (H : Chart m r u s co csc δ) (hf : lapse m u * fi = 1) :
    curvature δ (leviCivita δ (metric m r u fi s) (inverse m u fi csc)) 0 1 0 1 =
      2 * m * u ^ 3 * fi := by
  rw [curvature_eq m r u fi s co csc δ H hf]
  simp [sectional, metric]
  ring

end Coordinates

/-! ## Ingoing coordinates -/

section Ingoing

variable {A : Type*} [CommRing A] (m r u s co csc : A)

/-- The metric in ingoing coordinates `(v, r, θ, φ)`, with `v = t + r*` and
`dr* = dr / f`: the line element `-f dv² + 2 dv dr + r² (dθ² + sin² θ dφ²)`. -/
def ingoing : Matrix (Fin 4) (Fin 4) A :=
  !![-lapse m u, 1, 0, 0; 1, 0, 0, 0; 0, 0, r ^ 2, 0; 0, 0, 0, r ^ 2 * s ^ 2]

/-- The inverse metric in ingoing coordinates. It needs no `1/f`. -/
def ingoingInverse : Matrix (Fin 4) (Fin 4) A :=
  !![0, 1, 0, 0; 1, lapse m u, 0, 0; 0, 0, u ^ 2, 0; 0, 0, 0, u ^ 2 * csc ^ 2]

/-- The Christoffel symbols in ingoing coordinates. -/
def ingoingConnection : Fin 4 → Matrix (Fin 4) (Fin 4) A :=
  ![!![m * u ^ 2, 0, 0, 0; m * u ^ 2 * lapse m u, -(m * u ^ 2), 0, 0; 0, 0, 0, 0;
      0, 0, 0, 0],
    !![0, 0, 0, 0; -(m * u ^ 2), 0, 0, 0; 0, 0, u, 0; 0, 0, 0, u],
    !![0, 0, -r, 0; 0, 0, -(r * lapse m u), 0; 0, u, 0, 0; 0, 0, 0, co * csc],
    !![0, 0, 0, -(r * s ^ 2); 0, 0, 0, -(r * lapse m u * s ^ 2); 0, 0, 0, -(s * co);
      0, u, co * csc, 0]]

/-- The change of coordinates from `(t, r, θ, φ)` to `(v, r, θ, φ)`: `dv = dt + dr / f`,
with `fi` standing for `1/f`. -/
def jacobian (fi : A) : Matrix (Fin 4) (Fin 4) A :=
  !![1, fi, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem ingoing_symm : (ingoing m r u s)ᵀ = ingoing m r u s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ingoing]

theorem ingoing_inverse (hu : r * u = 1) (hs : s * csc = 1) :
    ingoing m r u s * ingoingInverse m u csc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ingoing, ingoingInverse, Matrix.mul_apply, Fin.sum_univ_four] <;> grind

theorem ingoing_torsion_free : TorsionFree (ingoingConnection m r u s co csc) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [ingoingConnection]

theorem ingoing_sphere : (ingoing m r u s).submatrix ![2, 3] ![2, 3] = sphereBlock r s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ingoing, sphereBlock]

/-- **The two charts describe one metric where `f ≠ 0`.** Pulling the ingoing metric back
along `dv = dt + dr / f` gives Schwarzschild's metric. -/
theorem ingoing_pullback {fi : A} (hf : lapse m u * fi = 1) :
    (jacobian fi)ᵀ * ingoing m r u s * jacobian fi = metric m r u fi s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, ingoing, metric, Matrix.mul_apply, Fin.sum_univ_four] <;> grind

variable [Algebra ℝ A] (δ : Fin 4 → Derivation ℝ A A)

theorem ingoing_compatible (H : Chart m r u s co csc δ) :
    Compatible δ (ingoingConnection m r u s co csc) (ingoing m r u s) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  have hl : lapse m u = 1 - 2 * m * u := rfl
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [ingoingConnection, ingoing, Matrix.mul_apply, Fin.sum_univ_four, Derivation.leibniz,
      Derivation.leibniz_pow, H.radius, H.sine, H.lapse_deriv] <;> grind

theorem ingoing_levi_civita (H : Chart m r u s co csc δ) :
    leviCivita δ (ingoing m r u s) (ingoingInverse m u csc) =
      ingoingConnection m r u s co csc := by
  funext c
  exact (leviCivita_unique δ _ _ _ (ingoing_symm m r u s)
    (ingoing_inverse m r u s csc H.radius_unit H.sine_unit)
    (ingoing_torsion_free m r u s co csc) (ingoing_compatible m r u s co csc δ H) c).symm

/-- The curvature of the three coordinate planes that contain the `v` direction. -/
theorem ingoing_curvature_v (H : Chart m r u s co csc δ) (d : Fin 4) (hd : 0 < d)
    (a b : Fin 4) :
    curvature δ (ingoingConnection m r u s co csc) 0 d a b =
      sectional m u 0 d * ((if a = 0 then ingoing m r u s d b else 0) -
        (if a = d then ingoing m r u s 0 b else 0)) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  have hl : lapse m u = 1 - 2 * m * u := rfl
  rw [curvature_apply, Fin.sum_univ_four]
  fin_cases d <;> (try simp at hd) <;> fin_cases a <;> fin_cases b <;>
    simp [ingoingConnection, ingoing, sectional, Derivation.leibniz, Derivation.leibniz_pow,
      H.mass, H.radius, H.sine, H.cosine, H.reciprocal, H.lapse_deriv, H.cosecant] <;>
    grind

/-- The curvature of the three coordinate planes that do not contain the `v` direction. -/
theorem ingoing_curvature_space (H : Chart m r u s co csc δ) (c d : Fin 4) (hc : 0 < c)
    (hcd : c < d) (a b : Fin 4) :
    curvature δ (ingoingConnection m r u s co csc) c d a b =
      sectional m u c d * ((if a = c then ingoing m r u s d b else 0) -
        (if a = d then ingoing m r u s c b else 0)) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  have hl : lapse m u = 1 - 2 * m * u := rfl
  rw [curvature_apply, Fin.sum_univ_four]
  fin_cases c <;> fin_cases d <;> (try simp at hc) <;> (try simp at hcd) <;>
    fin_cases a <;> fin_cases b <;>
    simp [ingoingConnection, ingoing, sectional, Derivation.leibniz, Derivation.leibniz_pow,
      H.mass, H.radius, H.sine, H.cosine, H.reciprocal, H.lapse_deriv, H.cosecant] <;>
    grind

/-- The curvature of each coordinate plane `c < d` in ingoing coordinates. -/
theorem ingoing_curvature_plane (H : Chart m r u s co csc δ) (c d : Fin 4) (hcd : c < d)
    (a b : Fin 4) :
    curvature δ (ingoingConnection m r u s co csc) c d a b =
      sectional m u c d * ((if a = c then ingoing m r u s d b else 0) -
        (if a = d then ingoing m r u s c b else 0)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ingoing_curvature_v m r u s co csc δ H d hcd a b
  · exact ingoing_curvature_space m r u s co csc δ H c d
      (lt_of_le_of_ne (Fin.zero_le c) (Ne.symm hc)) hcd a b

/-- **Every component of the Riemann tensor in ingoing coordinates.** It has the same
sectional form, with the same six numbers. -/
theorem ingoing_curvature_eq (H : Chart m r u s co csc δ) (a b c d : Fin 4) :
    curvature δ (leviCivita δ (ingoing m r u s) (ingoingInverse m u csc)) c d a b =
      sectional m u c d * ((if a = c then ingoing m r u s d b else 0) -
        (if a = d then ingoing m r u s c b else 0)) := by
  rw [ingoing_levi_civita m r u s co csc δ H]
  rcases lt_trichotomy c d with h | rfl | h
  · exact ingoing_curvature_plane m r u s co csc δ H c d h a b
  · rw [curvature_self, Matrix.zero_apply, sub_self, mul_zero]
  · rw [curvature_antisymm, Matrix.neg_apply,
      ingoing_curvature_plane m r u s co csc δ H d c h a b, sectional_symm]
    ring

/-- **The vacuum equation in ingoing coordinates.** No `1/f` appears, so this holds on the
horizon and inside it as well. -/
theorem ingoing_ricci_flat (H : Chart m r u s co csc δ) :
    ricci δ (leviCivita δ (ingoing m r u s) (ingoingInverse m u csc)) = 0 := by
  ext b d
  rw [ricci_of_sectional δ _ _ (sectional m u) (ingoing_curvature_eq m r u s co csc δ H) b d,
    sectional_column, zero_mul, Matrix.zero_apply]

theorem ingoing_einstein_vacuum (H : Chart m r u s co csc δ) :
    einstein δ (leviCivita δ (ingoing m r u s) (ingoingInverse m u csc)) (ingoing m r u s)
      (ingoingInverse m u csc) = 0 := by
  have h := AntiDeSitter.vacuum_of_ricci δ _ _ _ 0 0 (ingoing_symm m r u s)
    (ingoing_inverse m r u s csc H.radius_unit H.sine_unit)
    (by rw [ingoing_ricci_flat m r u s co csc δ H, zero_smul]) (by ring)
  rwa [zero_smul, add_zero] at h

end Ingoing

/-! ## Smooth functions -/

section Smooth

open scoped ContDiff
open AntiDeSitter (coord coord_deriv expCoord expCoord_deriv expCoord_inverse)

/-- Constant functions on `ℝ⁴`. -/
noncomputable def constFn (a : ℝ) : SmoothFn 4 := algebraMap ℝ (SmoothFn 4) a

/-- `cosh` of the coordinate `x 2` of `ℝ⁴`. It will be `1/sin θ`. -/
noncomputable def coshFn : SmoothFn 4 := (1 / 2 : ℝ) • (expCoord 2 1 + expCoord 2 (-1))

/-- `sinh` of the coordinate `x 2`. -/
noncomputable def sinhFn : SmoothFn 4 := (1 / 2 : ℝ) • (expCoord 2 1 - expCoord 2 (-1))

/-- `sin θ = 1 / cosh (x 2)`. -/
noncomputable def sine : SmoothFn 4 :=
  ⟨fun x => (Real.cosh (x 2))⁻¹, by
    change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (Real.cosh (x 2))⁻¹)
    exact ContDiff.inv (by fun_prop) fun x => (Real.cosh_pos _).ne'⟩

/-- `cos θ = -tanh (x 2)`. -/
noncomputable def cosine : SmoothFn 4 := -(sine * sinhFn)

/-- The factors that turn the derivatives of `ℝ⁴` into those along `t`, `r`, `θ`, `φ`. -/
noncomputable def scale : Fin 4 → SmoothFn 4 := ![1, expCoord 1 (-1), coshFn, 1]

/-- The derivatives along `t`, `r`, `θ` and `φ`. -/
noncomputable def frame (i : Fin 4) : Derivation ℝ (SmoothFn 4) (SmoothFn 4) :=
  scale i • smoothD 4 i

theorem frame_apply (i : Fin 4) (f : SmoothFn 4) : frame i f = scale i * smoothD 4 i f := rfl

theorem smoothD_coshFn (i : Fin 4) : smoothD 4 i coshFn = if i = 2 then sinhFn else 0 := by
  fin_cases i <;> simp [coshFn, sinhFn, expCoord_deriv, sub_eq_add_neg]

theorem smoothD_sinhFn (i : Fin 4) : smoothD 4 i sinhFn = if i = 2 then coshFn else 0 := by
  fin_cases i <;> simp [coshFn, sinhFn, expCoord_deriv, sub_eq_add_neg]

theorem coshFn_sq_sub : coshFn ^ 2 - sinhFn ^ 2 = 1 := by
  apply Subtype.ext
  funext x
  simp [coshFn, sinhFn, expCoord]
  rw [show -x 2 = -(x 2) from rfl, Real.exp_neg]
  field_simp
  ring

theorem sine_mul_coshFn : sine * coshFn = 1 := by
  apply Subtype.ext
  funext x
  simp [sine, coshFn, expCoord, Real.cosh_eq]
  field_simp

/-- The derivatives along the four directions commute, as coordinate derivatives must. -/
theorem frame_commuting : Commuting frame := by
  have hs : ∀ i j : Fin 4, i ≠ j → smoothD 4 i (scale j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [scale, expCoord_deriv, smoothD_coshFn]
  intro i j f
  by_cases h : i = j
  · rw [h]
  · simp only [frame_apply, Derivation.leibniz, smul_eq_mul, hs i j h, hs j i (Ne.symm h),
      smoothD_commuting 4 i j f]
    ring

theorem frame_sine (i : Fin 4) : frame i sine = if i = 2 then cosine else 0 := by
  have hs := sine_mul_coshFn
  rw [deriv_inv (frame i) (by rw [mul_comm]; exact hs), frame_apply, smoothD_coshFn]
  fin_cases i <;> simp [scale, cosine]
  linear_combination (sine * sinhFn) * hs

theorem frame_sinhFn (i : Fin 4) : frame i sinhFn = if i = 2 then coshFn * coshFn else 0 := by
  rw [frame_apply, smoothD_sinhFn]
  fin_cases i <;> simp [scale]

theorem frame_cosine (i : Fin 4) : frame i cosine = if i = 2 then -sine else 0 := by
  have hc := coshFn_sq_sub
  rw [cosine, map_neg, Derivation.leibniz, frame_sine, frame_sinhFn]
  fin_cases i <;> simp [cosine]
  linear_combination (-sine) * hc

/-! ### The outer region in Schwarzschild's coordinates -/

/-- The radius `r = 2m + e^ρ`, with `ρ` the coordinate `x 1`. As `ρ` runs over the real
line, `r` runs over the outer region `r > 2m`. -/
noncomputable def radius (m : ℝ) : SmoothFn 4 := constFn (2 * m) + expCoord 1 1

/-- The function `1/r`. It is smooth on all of `ℝ⁴` because `r > 0` when `m ≥ 0`. -/
noncomputable def reciprocal (m : ℝ) (hm : 0 ≤ m) : SmoothFn 4 :=
  ⟨fun x => (2 * m + Real.exp (x 1))⁻¹, by
    change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (2 * m + Real.exp (x 1))⁻¹)
    exact ContDiff.inv (by fun_prop) fun x =>
      (add_pos_of_nonneg_of_pos (by linarith) (Real.exp_pos _)).ne'⟩

/-- The function `1/f = r e^{-ρ}`. -/
noncomputable def lapseInv (m : ℝ) : SmoothFn 4 := radius m * expCoord 1 (-1)

theorem radius_mul_reciprocal (m : ℝ) (hm : 0 ≤ m) : radius m * reciprocal m hm = 1 := by
  apply Subtype.ext
  funext x
  have hpos : 0 < 2 * m + Real.exp (x 1) :=
    add_pos_of_nonneg_of_pos (by linarith) (Real.exp_pos _)
  simp [radius, reciprocal, constFn, expCoord]
  field_simp

theorem lapse_mul_lapseInv (m : ℝ) (hm : 0 ≤ m) :
    lapse (constFn m) (reciprocal m hm) * lapseInv m = 1 := by
  have hu := radius_mul_reciprocal m hm
  have he : expCoord (n := 4) 1 1 * expCoord 1 (-1) = 1 := expCoord_inverse 1 1
  have h2 : constFn (2 * m) = 2 * constFn m := by
    simp only [constFn, two_mul, map_add]
  simp only [lapse, lapseInv, radius] at hu ⊢
  rw [h2] at hu ⊢
  linear_combination (-(2 * constFn m * expCoord 1 (-1))) * hu + he

theorem frame_radius (m : ℝ) (i : Fin 4) : frame i (radius m) = if i = 1 then 1 else 0 := by
  have he : expCoord (n := 4) 1 (-1) * expCoord 1 1 = 1 := by
    simpa using expCoord_inverse (n := 4) 1 (-1)
  rw [frame_apply]
  fin_cases i <;> simp [scale, radius, constFn, expCoord_deriv, he]

/-- The data of Schwarzschild's coordinates hold for these smooth functions. -/
theorem smooth_chart (m : ℝ) (hm : 0 ≤ m) :
    Chart (constFn m) (radius m) (reciprocal m hm) sine cosine coshFn frame where
  radius_unit := radius_mul_reciprocal m hm
  sine_unit := sine_mul_coshFn
  mass _ := Derivation.map_algebraMap _ _
  radius := frame_radius m
  sine := frame_sine
  cosine := frame_cosine

/-- Schwarzschild's metric on the outer region, with `m = G M`. -/
noncomputable def schwarzschild (G M : ℝ) (h : 0 ≤ G * M) :=
  metric (constFn (G * M)) (radius (G * M)) (reciprocal (G * M) h) (lapseInv (G * M)) sine

noncomputable def schwarzschildInv (G M : ℝ) (h : 0 ≤ G * M) :=
  inverse (constFn (G * M)) (reciprocal (G * M) h) (lapseInv (G * M)) coshFn

/-- **Schwarzschild's solution on the outer region.** For smooth functions and the coordinate
derivatives along `t`, `r`, `θ`, `φ`, the Ricci tensor vanishes. -/
theorem smooth_ricci (G M : ℝ) (h : 0 ≤ G * M) :
    ricci frame (leviCivita frame (schwarzschild G M h) (schwarzschildInv G M h)) = 0 :=
  ricci_flat _ _ _ _ _ _ _ frame (smooth_chart (G * M) h) (lapse_mul_lapseInv (G * M) h)

/-- Einstein's equation in vacuum on the outer region. -/
theorem smooth_einstein (G M : ℝ) (h : 0 ≤ G * M) :
    einstein frame (leviCivita frame (schwarzschild G M h) (schwarzschildInv G M h))
      (schwarzschild G M h) (schwarzschildInv G M h) = 0 :=
  einstein_vacuum _ _ _ _ _ _ _ frame (smooth_chart (G * M) h) (lapse_mul_lapseInv (G * M) h)

/-! ### What the four coordinates are -/

/-- The polar angle `θ = 2 arctan (e^{x 2})`. -/
noncomputable def polar : SmoothFn 4 :=
  ⟨fun x => 2 * Real.arctan (Real.exp (x 2)), by
    change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => 2 * Real.arctan (Real.exp (x 2)))
    exact contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))⟩

theorem frame_polar (i : Fin 4) : frame i polar = if i = 2 then 1 else 0 := by
  apply Subtype.ext
  funext x
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ => 2 * Real.arctan (Real.exp (y 2)))
      ((2 : ℝ) • ((1 / (1 + Real.exp (x 2) ^ 2)) •
        (Real.exp (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2))) x :=
    ((hasFDerivAt_apply 2 x).exp.arctan).const_mul 2
  rw [frame_apply, Subalgebra.coe_mul, Pi.mul_apply, smoothD_apply]
  change _ * fderiv ℝ (fun y : Fin 4 → ℝ => 2 * Real.arctan (Real.exp (y 2))) x _ = _
  rw [hd.fderiv]
  fin_cases i <;> simp [scale, coshFn, expCoord]
  rw [Real.exp_neg]
  field_simp
  ring

/-- The four coordinates `t`, `r`, `θ`, `φ` of the outer region, as smooth functions. -/
noncomputable def chartCoord (m : ℝ) : Fin 4 → SmoothFn 4 :=
  ![coord 0, radius m, polar, coord 3]

/-- **The frame is the coordinate frame of `(t, r, θ, φ)`.** The derivative along each of the
four directions of each of the four coordinates is one or zero. -/
theorem frame_chartCoord (m : ℝ) (i j : Fin 4) :
    frame i (chartCoord m j) = if i = j then 1 else 0 := by
  have h0 : frame i (coord 0) = if i = 0 then 1 else 0 := by
    rw [frame_apply, coord_deriv]
    fin_cases i <;> simp [scale]
  have h3 : frame i (coord 3) = if i = 3 then 1 else 0 := by
    rw [frame_apply, coord_deriv]
    fin_cases i <;> simp [scale]
  fin_cases j <;> simp [chartCoord, h0, h3, frame_radius, frame_polar]

theorem sine_eq (x : Fin 4 → ℝ) :
    (sine : (Fin 4 → ℝ) → ℝ) x = Real.sin ((polar : (Fin 4 → ℝ) → ℝ) x) := by
  have hq : 0 < √(1 + Real.exp (x 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.exp (x 2) ^ 2 by positivity)
  change (Real.cosh (x 2))⁻¹ = Real.sin (2 * Real.arctan (Real.exp (x 2)))
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, Real.cosh_eq, Real.exp_neg]
  field_simp
  rw [hq2]
  ring

theorem cosine_eq (x : Fin 4 → ℝ) :
    (cosine : (Fin 4 → ℝ) → ℝ) x = Real.cos ((polar : (Fin 4 → ℝ) → ℝ) x) := by
  have hq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.exp (x 2) ^ 2 by positivity)
  change -((Real.cosh (x 2))⁻¹ * ((1 / 2 : ℝ) * (Real.exp (1 * x 2) - Real.exp (-1 * x 2)))) =
    Real.cos (2 * Real.arctan (Real.exp (x 2)))
  rw [Real.cos_two_mul, Real.cos_arctan, Real.cosh_eq, one_mul, neg_one_mul, Real.exp_neg,
    div_pow, hq2]
  field_simp
  ring

/-- The angle runs over the open interval `(0, π)`, and reaches each of its points once. -/
theorem polar_bij (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    ∃! y : ℝ, 2 * Real.arctan (Real.exp y) = θ := by
  have hp := Real.pi_pos
  have ht : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith)
    (by linarith)
  refine ⟨Real.log (Real.tan (θ / 2)), ?_, fun y hy => ?_⟩
  · show 2 * Real.arctan (Real.exp (Real.log (Real.tan (θ / 2)))) = θ
    rw [Real.exp_log ht, Real.arctan_tan (by linarith) (by linarith)]
    ring
  · replace hy : 2 * Real.arctan (Real.exp y) = θ := hy
    have h1 : Real.arctan (Real.exp y) = Real.arctan (Real.tan (θ / 2)) := by
      rw [Real.arctan_tan (by linarith) (by linarith)]
      linarith
    rw [← Real.exp_log ht] at h1
    exact Real.exp_injective (Real.arctan_injective h1)

theorem polar_mem (x : Fin 4 → ℝ) :
    0 < (polar : (Fin 4 → ℝ) → ℝ) x ∧ (polar : (Fin 4 → ℝ) → ℝ) x < Real.pi := by
  change 0 < 2 * Real.arctan (Real.exp (x 2)) ∧ 2 * Real.arctan (Real.exp (x 2)) < Real.pi
  have h1 := Real.arctan_pos.2 (Real.exp_pos (x 2))
  have h2 := Real.arctan_lt_pi_div_two (Real.exp (x 2))
  constructor <;> linarith

/-- The radius runs over `(2m, ∞)`, and reaches each of its points once. -/
theorem radius_bij (m r : ℝ) (hr : 2 * m < r) : ∃! y : ℝ, 2 * m + Real.exp y = r := by
  refine ⟨Real.log (r - 2 * m), ?_, fun y hy => ?_⟩
  · show 2 * m + Real.exp (Real.log (r - 2 * m)) = r
    rw [Real.exp_log (by linarith)]
    ring
  · replace hy : 2 * m + Real.exp y = r := hy
    rw [← hy, add_sub_cancel_left, Real.log_exp]

theorem radius_eq (m : ℝ) (x : Fin 4 → ℝ) :
    (radius m : (Fin 4 → ℝ) → ℝ) x = 2 * m + Real.exp (x 1) := by
  simp [radius, constFn, expCoord]

/-- **The solution is curved.** When `G M > 0` the component `R^t_{rtr}` of the smooth outer
solution is nonzero at every point `x`: its value there is positive. So this is not flat
space. -/
theorem smooth_not_flat (G M : ℝ) (h : 0 < G * M) (x : Fin 4 → ℝ) :
    0 < ((curvature frame (leviCivita frame (schwarzschild G M h.le)
      (schwarzschildInv G M h.le)) 0 1 0 1 : SmoothFn 4) : (Fin 4 → ℝ) → ℝ) x := by
  unfold schwarzschild schwarzschildInv
  rw [radial_tide _ _ _ _ _ _ _ frame (smooth_chart (G * M) h.le)
    (lapse_mul_lapseInv (G * M) h.le)]
  have hr : 0 < 2 * (G * M) + Real.exp (x 1) := by positivity
  rw [show (2 : SmoothFn 4) = constFn 2 from (map_ofNat _ 2).symm]
  simp [constFn, reciprocal, lapseInv, radius, expCoord]
  positivity

/-! ### Ingoing coordinates on all of `r > 0` -/

theorem frame_exp (i : Fin 4) : frame i (expCoord 1 1) = if i = 1 then 1 else 0 := by
  have he : expCoord (n := 4) 1 (-1) * expCoord 1 1 = 1 := by
    simpa using expCoord_inverse (n := 4) 1 (-1)
  rw [frame_apply]
  fin_cases i <;> simp [scale, expCoord_deriv, he]

/-- With `r = e^ρ`, the ingoing chart covers every radius `r > 0`: outside the horizon, on it
and inside it. -/
theorem ingoing_smooth_chart (m : ℝ) :
    Chart (constFn m) (expCoord 1 1) (expCoord 1 (-1)) sine cosine coshFn frame where
  radius_unit := expCoord_inverse 1 1
  sine_unit := sine_mul_coshFn
  mass _ := Derivation.map_algebraMap _ _
  radius := frame_exp
  sine := frame_sine
  cosine := frame_cosine

/-- **The vacuum equation across the horizon.** In ingoing coordinates with `r = e^ρ`, the
Ricci tensor vanishes at every radius `r > 0`, for every mass. -/
theorem ingoing_smooth_ricci (G M : ℝ) :
    ricci frame (leviCivita frame
      (ingoing (constFn (G * M)) (expCoord 1 1) (expCoord 1 (-1)) sine)
      (ingoingInverse (constFn (G * M)) (expCoord 1 (-1)) coshFn)) = 0 :=
  ingoing_ricci_flat _ _ _ _ _ _ frame (ingoing_smooth_chart (G * M))

theorem ingoing_smooth_einstein (G M : ℝ) :
    einstein frame (leviCivita frame
      (ingoing (constFn (G * M)) (expCoord 1 1) (expCoord 1 (-1)) sine)
      (ingoingInverse (constFn (G * M)) (expCoord 1 (-1)) coshFn))
      (ingoing (constFn (G * M)) (expCoord 1 1) (expCoord 1 (-1)) sine)
      (ingoingInverse (constFn (G * M)) (expCoord 1 (-1)) coshFn) = 0 :=
  ingoing_einstein_vacuum _ _ _ _ _ _ frame (ingoing_smooth_chart (G * M))

end Smooth

/-! ## The horizon -/

section Horizon

open Real

/-- **The lapse vanishes exactly at the Schwarzschild radius `2 G M`.** -/
theorem lapse_eq_zero_iff (G M r : ℝ) (hr : r ≠ 0) :
    lapse (G * M) r⁻¹ = 0 ↔ r = 2 * G * M := by
  unfold lapse
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    subst h
    rw [show 2 * (G * M) = 2 * G * M by ring, mul_inv_cancel₀ hr, sub_self]

theorem lapse_pos {G M r : ℝ} (hr : 0 < r) (h : 2 * G * M < r) : 0 < lapse (G * M) r⁻¹ := by
  unfold lapse
  rw [sub_pos, ← div_eq_mul_inv, div_lt_one hr]
  linarith

theorem lapse_neg {G M r : ℝ} (hr : 0 < r) (h : r < 2 * G * M) : lapse (G * M) r⁻¹ < 0 := by
  unfold lapse
  rw [sub_neg, ← div_eq_mul_inv, one_lt_div hr]
  linarith

/-- The tortoise coordinate `r* = r + 2m log |r - 2m|`. The advanced time of the ingoing
chart is `v = t + r*`. -/
noncomputable def tortoise (m r : ℝ) : ℝ := r + 2 * m * Real.log (r - 2 * m)

/-- Away from the horizon `dr*/dr = 1/f`, so that `dv = dt + dr / f` as in `jacobian`. -/
theorem tortoise_deriv {m r : ℝ} (hr : r ≠ 0) (h : r ≠ 2 * m) :
    HasDerivAt (tortoise m) (lapse m r⁻¹)⁻¹ r := by
  have h1 : r - 2 * m ≠ 0 := sub_ne_zero.2 h
  have e1 : lapse m r⁻¹ = (r - 2 * m) / r := by
    unfold lapse
    rw [sub_div, div_self hr]
    ring
  have hX := mul_inv_cancel₀ h1
  have hd := (hasDerivAt_id r).add
    ((((hasDerivAt_id r).sub_const (2 * m)).log h1).const_mul (2 * m))
  rw [e1, inv_div]
  refine hd.congr_deriv ?_
  simp only [id]
  linear_combination (-1 : ℝ) * hX

/-- The area of the sphere of radius `ρ`, from the metric: the integral over `θ ∈ (0, π)` and
`φ ∈ (0, 2π)` of the square root of the determinant of the angular block. -/
noncomputable def sphereArea (ρ : ℝ) : ℝ :=
  ∫ θ in (0)..π, ∫ _ in (0)..(2 * π), √(sphereBlock ρ (sin θ)).det

theorem sphere_area (ρ : ℝ) : sphereArea ρ = 4 * π * ρ ^ 2 := by
  have h : Set.EqOn (fun θ => ∫ _ in (0)..(2 * π), √(sphereBlock ρ (sin θ)).det)
      (fun θ => 2 * π * (ρ ^ 2 * sin θ)) (Set.uIcc 0 π) := by
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    simp only [intervalIntegral.integral_const, smul_eq_mul, sphereBlock, Matrix.det_fin_two_of]
    rw [show ρ ^ 2 * (ρ ^ 2 * sin θ ^ 2) - 0 * 0 = (ρ ^ 2 * sin θ) ^ 2 by ring,
      sqrt_sq (mul_nonneg (sq_nonneg ρ) hs)]
    ring
  rw [sphereArea, intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

/-- **The horizon has the area of `Scales.area`.** The sphere at the radius `2 G M` has area
`4 π (2 G M)²`, the area used by `AreaCapacity` (with `c = 1`). -/
theorem horizon_area (G M : ℝ) : sphereArea (2 * G * M) = Scales.area G 1 M := by
  rw [sphere_area, Scales.area]
  ring

/-- On the horizon the generator `∂_v` is carried into itself with the rate `m/r²`. -/
theorem horizon_generator {A : Type*} [CommRing A] (m r u s co csc : A)
    (h : lapse m u = 0) (a : Fin 4) :
    ingoingConnection m r u s co csc 0 a 0 = if a = 0 then m * u ^ 2 else 0 := by
  fin_cases a <;> simp [ingoingConnection, h]

/-- **The surface gravity.** At `r = 2m` the rate `m/r²` is `1/(4m)`, the surface gravity
that `Unruh.lean` reads off the slope of the lapse (with `c = 1`). -/
theorem surface_gravity {m : ℝ} (hm : m ≠ 0) :
    m * (2 * m)⁻¹ ^ 2 = Unruh.surfaceGravity 1 (2 * m) := by
  rw [Unruh.surfaceGravity_eq 1 (2 * m) (by positivity)]
  field_simp

end Horizon

/-! ## Nothing inside can signal out -/

section Causal

open Set

/-- The ingoing metric at a point of radius `r` and `sin θ = s`, applied to two vectors. -/
noncomputable def form (m r s : ℝ) (X Y : Fin 4 → ℝ) : ℝ :=
  X ⬝ᵥ (ingoing m r r⁻¹ s *ᵥ Y)

theorem form_eq (m r s : ℝ) (X Y : Fin 4 → ℝ) :
    form m r s X Y = -lapse m r⁻¹ * X 0 * Y 0 + X 0 * Y 1 + X 1 * Y 0 +
      r ^ 2 * X 2 * Y 2 + r ^ 2 * s ^ 2 * X 3 * Y 3 := by
  simp [form, ingoing, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- The outgoing radial light direction `∂_v + (f/2) ∂_r`. -/
noncomputable def outgoingRay (m r : ℝ) : Fin 4 → ℝ := ![1, lapse m r⁻¹ / 2, 0, 0]

/-- The ingoing radial light direction `-∂_r`. -/
def ingoingRay : Fin 4 → ℝ := ![0, -1, 0, 0]

/-- The future: the sum of the two radial light directions. -/
noncomputable def future (m r : ℝ) : Fin 4 → ℝ := outgoingRay m r + ingoingRay

theorem outgoing_null (m r s : ℝ) : form m r s (outgoingRay m r) (outgoingRay m r) = 0 := by
  rw [form_eq]
  simp [outgoingRay]
  ring

theorem ingoing_null (m r s : ℝ) : form m r s ingoingRay ingoingRay = 0 := by
  rw [form_eq]
  simp [ingoingRay]

/-- The future direction is timelike at every radius. -/
theorem future_timelike (m r s : ℝ) : form m r s (future m r) (future m r) = -2 := by
  rw [form_eq]
  simp [future, outgoingRay, ingoingRay]
  ring

/-- Outside the horizon the future direction and the time direction `∂_t` of a hovering
observer lie in the same half of the light cone. -/
theorem future_agrees (m r s : ℝ) (hf : 0 < lapse m r⁻¹) :
    form m r s (future m r) ![1, 0, 0, 0] < 0 := by
  rw [form_eq]
  simp [future, outgoingRay, ingoingRay]
  linarith

/-- A vector is future causal when its square is not positive and it lies on the side of
`future`. -/
def FutureCausal (m r s : ℝ) (X : Fin 4 → ℝ) : Prop :=
  form m r s X X ≤ 0 ∧ form m r s X (future m r) < 0

/-- Along a future causal vector the advanced time `v` does not decrease. -/
theorem advanced_time {m r s : ℝ} {X : Fin 4 → ℝ} (hX : FutureCausal m r s X) : 0 ≤ X 0 := by
  obtain ⟨h1, h2⟩ := hX
  rw [form_eq] at h1 h2
  simp [future, outgoingRay, ingoingRay] at h2
  by_contra hneg
  replace hneg : X 0 < 0 := not_le.mp hneg
  have hA : 0 ≤ r ^ 2 * X 2 * X 2 + r ^ 2 * s ^ 2 * X 3 * X 3 := by
    have := sq_nonneg (r * X 2)
    have := sq_nonneg (r * s * X 3)
    nlinarith
  nlinarith [mul_pos_of_neg_of_neg hneg hneg]

/-- **Inside the horizon `r` decreases along every future causal vector.** -/
theorem trapped {m r s : ℝ} {X : Fin 4 → ℝ} (hr : 0 < r) (hin : r < 2 * m)
    (hX : FutureCausal m r s X) : X 1 < 0 := by
  have h0 := advanced_time hX
  have hf : lapse m r⁻¹ < 0 := by
    simpa [one_mul] using lapse_neg (G := 1) (M := m) hr (by linarith)
  obtain ⟨h1, h2⟩ := hX
  rw [form_eq] at h1 h2
  simp [future, outgoingRay, ingoingRay] at h2
  have hA : 0 ≤ r ^ 2 * X 2 * X 2 + r ^ 2 * s ^ 2 * X 3 * X 3 := by
    have := sq_nonneg (r * X 2)
    have := sq_nonneg (r * s * X 3)
    nlinarith
  rcases h0.eq_or_lt with h | h
  · rw [← h] at h2
    linarith
  · have hfx : lapse m r⁻¹ * X 0 * X 0 < 0 := by
      have := mul_neg_of_neg_of_pos hf h
      nlinarith
    by_contra hpos
    replace hpos : 0 ≤ X 1 := not_lt.mp hpos
    nlinarith [mul_nonneg h.le hpos]

/-- **No future causal curve leaves the inside.** Take a curve in ingoing coordinates whose
velocity is future causal at every time and which stays at `r > 0`. If it starts inside the
horizon, then its radius strictly decreases, and it never reaches the radius `2m`. -/
theorem no_escape {m a b : ℝ} {γ γ' : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < γ t 1)
    (hfut : ∀ t ∈ Icc a b, FutureCausal m (γ t 1) (Real.sin (γ t 2)) (γ' t))
    (hin : γ a 1 < 2 * m) :
    (∀ t ∈ Icc a b, γ t 1 < 2 * m) ∧ StrictAntiOn (fun t => γ t 1) (Icc a b) := by
  have hR : ∀ t ∈ Icc a b, HasDerivAt (fun t => γ t 1) (γ' t 1) t :=
    fun t ht => hasDerivAt_pi.mp (hγ t ht) 1
  have hcont : ContinuousOn (fun t => γ t 1) (Icc a b) :=
    fun t ht => (hR t ht).continuousAt.continuousWithinAt
  have hle : ∀ t ∈ Icc a b, γ t 1 ≤ γ a 1 := by
    intro t ht
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => γ a 1) (B' := fun _ => 0)
      hcont (fun x hx => (hR x (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl
      (fun x => hasDerivAt_const x _) (fun x hx heq => ?_) ht
    have hx := Ico_subset_Icc_self hx
    exact trapped (hpos x hx) (heq.trans_lt hin) (hfut x hx)
  have hlt : ∀ t ∈ Icc a b, γ t 1 < 2 * m := fun t ht => (hle t ht).trans_lt hin
  refine ⟨hlt, strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun x hx => ?_⟩
  rw [interior_Icc] at hx
  have hx := Ioo_subset_Icc_self hx
  rw [(hR x hx).deriv]
  exact trapped (hpos x hx) (hlt x hx) (hfut x hx)

end Causal

end FromAxioms.Schwarzschild
