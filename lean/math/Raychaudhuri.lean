import math.Horizon

/-!
# The geometric half of Jacobson's argument

`Horizon.lean` proves the algebraic half of Jacobson's argument. This file proves the
geometric half, from one fact about curved spacetime that is taken as given.

## What is taken as given

* **Geodesic deviation.** Follow a thin bundle of light rays along one of them, with `s`
  measuring how far along. Let `J s` be the matrix that turns the sideways separations at the
  start into the sideways separations at `s`. Then `J'' = -K J`, where `K s` is the tidal
  matrix at `s`, the curvature `R(e_a, k, e_b, k)` on two unit vectors `e` across the ray.
  This is the structure `Deviation` below. It is a hypothesis in this file. For a pencil of
  rays of a smooth metric, in a chart orthonormal at its starting event, it holds near that
  event (`Rays.Pencil.deviation`). Beyond the metric and nonzero `ħ`, `G` and `κ`,
  `Rays.jacobson_of_metric` assumes only a symmetric stress tensor and the local heat law
  `Rays.LocalHeat`. That the trace of `K` is the curvature along the ray, `R(k, k)`, is
  proved for every light ray (`screen_trace_eq_ricci`).
* **The temperature of a horizon.** A horizon with surface gravity `κ` has the temperature
  `ħ κ / (2 π)`. Units are chosen so that `c = 1` and Boltzmann's constant is `1`.
* **Entropy is a multiple of area.** A patch of horizon of area `A` hides the entropy `η A`.
  Jacobson's argument uses this local entropy law and reversible heat flow.
  An upper bound on the number of readable states does not give that equality.
* **The heat is weighted by the boost.** The heat that crosses the horizon is the flow of
  energy `T(k, k)` along each ray weighted by `κ s`, the boost that keeps the local horizon
  (`heat`). This choice is Jacobson's, and the derivation of Einstein's equation needs it.

## What is proved

* `riccati_of_jacobi`: the matrix `B = J' J⁻¹` obeys `B' = -K - B B`.
* `raychaudhuri`: its trace, the expansion `θ`, obeys `θ' = -tr (B B) - tr K`.
  `trace_sq_of_parts` splits `tr (B B)` into expansion, shear and twist.
  `raychaudhuri_usual_form` is the usual form `θ' = -θ² / m - tr (σ σ) - tr (ω ω) - tr K`,
  and `raychaudhuri_two` is its case of two sideways directions.
* `area_rate`: the area of the bundle changes at the rate `θ` times the area.
* `focusing`: where the bundle is parallel, `θ' = -tr K`. So `θ(s) = -ρ s` to first order,
  with `ρ = tr K`.
* `areaChange_limit` and `heat_limit`: over the stretch from `-ε` to `0`, the area gained is
  `ρ ε² / 2` and the heat that crosses is `κ T(k, k) ε² / 2`, both to leading order.
* `clausius_gives_light_ray_relation`: if heat equals temperature times the change of entropy
  for every short stretch, then `T(k, k) = (ħ η / (2 π)) ρ`.
  With `η = 1 / (4 ħ G)` that is `8 π G T(k, k) = R(k, k)`.
* `jacobson_geometric_half`: if this holds for every light ray at one point, then
  `R + f g = 8 π G T` there, for one number `f`. This joins the file to `Horizon.lean`.
  It takes the trace of the tidal matrix as a hypothesis, `htidal`.
* `screen_trace_eq_ricci`: for every light ray with a screen, the trace of the tidal matrix
  `R(e_a, k, e_b, k)` is `R(k, k)`, for any curvature tensor that changes sign when either
  pair of slots is swapped. `exists_screenFrame`: every light ray `k ≠ 0` has a screen.
* `jacobson_geometric_half_of_riemann`: `jacobson_geometric_half` with `htidal` derived from
  `screen_trace_eq_ricci`. `jacobson_riemann_assumptions_can_hold` shows that its
  assumptions can all be met. `GravityLinks.jacobson_from_screen` makes the same join
  through `LightSheets.screen_trace`.
  `clausius_on_every_light_ray_gives_einstein` is the same step stated for the expansions
  alone, and `einstein_gives_clausius` is its converse in the simplest model.
* `true_area_limit`: the true area `det J` of the bundle changes by the same amount.
* `example_bundle` and `jacobson_assumptions_can_hold`: the assumptions can be met. The
  second one meets all seven assumptions of `jacobson_geometric_half` at once, at any point
  where `R + f g = 8 π G T`.

Derivatives of matrices use the ordinary topology on matrices. By `hasDerivAt_matrix_iff`
that is the same as taking the derivative of every entry. No norm on matrices appears in any
statement.
-/

namespace Theory.Raychaudhuri

open Matrix Filter Topology MeasureTheory
open Theory.Horizon

variable {m : ℕ}

/-! ## Derivatives of matrices

The statements in this file use the ordinary topology on matrices, entry by entry. The
proofs of this section borrow a norm, because the product rule and the rule for inverses are
stated in the library for normed algebras. -/

section Normed

open scoped Matrix.Norms.Operator

/-- A matrix that depends on `s` has a derivative exactly when each of its entries has one. -/
theorem hasDerivAt_matrix_iff (M : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (M' : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t := by
  constructor
  · intro h i j
    let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    exact (L.hasFDerivAt (x := M t)).comp_hasDerivAt t h
  · intro h
    have hsum : HasDerivAt (fun s => ∑ i, ∑ j, M s i j • Matrix.single i j (1 : ℝ))
        (∑ i, ∑ j, M' i j • Matrix.single i j (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).smul_const _
    have e1 : (fun s => ∑ i, ∑ j, M s i j • Matrix.single i j (1 : ℝ)) = M := by
      funext s
      conv_rhs => rw [Matrix.matrix_eq_sum_single (M s)]
      simp [Matrix.smul_single]
    have e2 : (∑ i, ∑ j, M' i j • Matrix.single i j (1 : ℝ)) = M' := by
      conv_rhs => rw [Matrix.matrix_eq_sum_single M']
      simp [Matrix.smul_single]
    rwa [e1, e2] at hsum

/-- The trace passes through the derivative. -/
theorem hasDerivAt_trace {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {M' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (h : HasDerivAt M M' t) : HasDerivAt (fun s => (M s).trace) M'.trace t := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin m) ℝ ℝ)
  exact (L.hasFDerivAt (x := M t)).comp_hasDerivAt t h

/-- The product rule for matrices. The order of the factors is kept. -/
theorem hasDerivAt_mul {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {A' B' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t :=
  HasDerivAt.fun_mul hA hB

/-- The derivative of the inverse of a matrix: `(J⁻¹)' = -J⁻¹ J' J⁻¹`. -/
theorem hasDerivAt_inv {J : ℝ → Matrix (Fin m) (Fin m) ℝ} {J₁ : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (hJ : HasDerivAt J J₁ t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (fun s => (J s)⁻¹) (-((J t)⁻¹ * J₁ * (J t)⁻¹)) t := by
  obtain ⟨u, hu⟩ : IsUnit (J t) := (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet)
  have h1 : HasFDerivAt (Ring.inverse : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin m) (Fin m) ℝ) ↑u⁻¹ ↑u⁻¹) (J t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have h2 := h1.comp_hasDerivAt t hJ
  have hinv : ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) = (J t)⁻¹ := by
    rw [← hu, Matrix.coe_units_inv]
  have e : (Ring.inverse ∘ J) = fun s => (J s)⁻¹ := by
    funext s
    simp [Matrix.nonsing_inv_eq_ringInverse]
  have h3 : (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin m) (Fin m) ℝ) ↑u⁻¹ ↑u⁻¹) J₁
      = -((J t)⁻¹ * J₁ * (J t)⁻¹) := by
    rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv]
  rw [e, h3] at h2
  exact h2

/-- A matrix that has a derivative at `t` is continuous at `t`. -/
theorem continuousAt_of_hasDerivAt {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {M' : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (h : HasDerivAt M M' t) : ContinuousAt M t :=
  HasDerivAt.continuousAt h

end Normed

/-! ## Geodesic deviation, and the equation it gives -/

/-- **Geodesic deviation at the moment `t`.** Follow a thin bundle of light rays. `J s` is
the matrix of sideways separations at `s`, `J' s` is its rate of change, and `K s` is the
tidal matrix. The law of geodesic deviation says `J'' = -K J`.

This is the one fact about curved spacetime that the file takes as given. -/
structure Deviation (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Prop where
  /-- `J'` is the rate of change of `J`. -/
  velocity : HasDerivAt J (J' t) t
  /-- The law of geodesic deviation, `J'' = -K J`. -/
  law : HasDerivAt J' (-(K t * J t)) t

/-- The matrix `B = J' J⁻¹`. It says how fast neighboring rays move apart, as a fraction of
their separation. -/
noncomputable def deformation (J J' : ℝ → Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  J' s * (J s)⁻¹

/-- The expansion `θ`, the trace of `B`. It is the rate at which the bundle widens. -/
noncomputable def expansion (J J' : ℝ → Matrix (Fin m) (Fin m) ℝ) (s : ℝ) : ℝ :=
  (deformation J J' s).trace

/-- **From geodesic deviation to the Riccati equation.** If `J'' = -K J` and `J` can be
inverted, then `B = J' J⁻¹` obeys `B' = -K - B B`. -/
theorem riccati_of_jacobi (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (deformation J J') (-K t - deformation J J' t * deformation J J' t) t := by
  have hN := hasDerivAt_inv h.velocity hdet
  have hB := hasDerivAt_mul h.law hN
  have hunit : IsUnit (J t).det := IsUnit.mk0 _ hdet
  have e : -(K t * J t) * (J t)⁻¹ + J' t * -((J t)⁻¹ * J' t * (J t)⁻¹)
      = -K t - deformation J J' t * deformation J J' t := by
    unfold deformation
    rw [neg_mul, Matrix.mul_assoc (K t), Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    noncomm_ring
  rw [e] at hB
  exact hB

/-- **Raychaudhuri's equation.** The expansion obeys `θ' = -tr (B B) - tr K`. -/
theorem raychaudhuri (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (expansion J J')
      (-(deformation J J' t * deformation J J' t).trace - (K t).trace) t := by
  have hB := hasDerivAt_trace (riccati_of_jacobi J J' K t h hdet)
  have e : (-K t - deformation J J' t * deformation J J' t).trace
      = -(deformation J J' t * deformation J J' t).trace - (K t).trace := by
    rw [Matrix.trace_sub, Matrix.trace_neg]
    ring
  rw [e] at hB
  exact hB

/-! ## Expansion, shear and twist -/

/-- The square of a symmetric matrix has a trace that is not negative. -/
theorem trace_sq_symm_nonneg (σ : Matrix (Fin m) (Fin m) ℝ) (hσ : σ.IsSymm) :
    0 ≤ (σ * σ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [hσ.apply i j]
  exact mul_self_nonneg _

/-- The square of an antisymmetric matrix has a trace that is not positive. -/
theorem trace_sq_antisymm_nonpos (ω : Matrix (Fin m) (Fin m) ℝ) (hω : ωᵀ = -ω) :
    (ω * ω).trace ≤ 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have hji : ω j i = -ω i j := by
    have := congrFun (congrFun hω i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji]
  nlinarith [mul_self_nonneg (ω i j)]

/-- **The three parts of `tr (B B)`.** Write `B` as a multiple of the identity with trace
`θ`, plus a symmetric part `σ` with no trace, plus an antisymmetric part `ω`. Then
`tr (B B) = θ² / m + tr (σ σ) + tr (ω ω)`. Here `m` is the number of sideways directions,
which is two for light rays in our spacetime. -/
theorem trace_sq_of_parts (θ : ℝ) (σ ω : Matrix (Fin m) (Fin m) ℝ) (hσ : σ.IsSymm)
    (hσ0 : σ.trace = 0) (hω : ωᵀ = -ω) :
    (((θ / m) • (1 : Matrix (Fin m) (Fin m) ℝ) + σ + ω) * ((θ / m) • 1 + σ + ω)).trace
      = θ ^ 2 / m + (σ * σ).trace + (ω * ω).trace := by
  have hω0 : ω.trace = 0 := by
    have h1 : ωᵀ.trace = ω.trace := Matrix.trace_transpose ω
    rw [hω, Matrix.trace_neg] at h1
    linarith
  have hσω : (σ * ω).trace = 0 := by
    have h1 : ((σ * ω)ᵀ).trace = (σ * ω).trace := Matrix.trace_transpose _
    rw [Matrix.transpose_mul, hω, hσ.eq, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm] at h1
    linarith
  have hωσ : (ω * σ).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact hσω
  have expand : ((θ / m) • (1 : Matrix (Fin m) (Fin m) ℝ) + σ + ω) * ((θ / m) • 1 + σ + ω)
      = ((θ / m) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) + (2 * (θ / m)) • σ
        + (2 * (θ / m)) • ω + σ * σ + σ * ω + ω * σ + ω * ω := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add]
    module
  rw [expand]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hσ0,
    hω0, hσω, hωσ, smul_eq_mul]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The same for two sideways directions: `tr (B B) = θ² / 2 + tr (σ σ) + tr (ω ω)`. -/
theorem trace_sq_of_parts_two (θ : ℝ) (σ ω : Matrix (Fin 2) (Fin 2) ℝ) (hσ : σ.IsSymm)
    (hσ0 : σ.trace = 0) (hω : ωᵀ = -ω) :
    (((θ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + σ + ω) * ((θ / 2) • 1 + σ + ω)).trace
      = θ ^ 2 / 2 + (σ * σ).trace + (ω * ω).trace := by
  have h := trace_sq_of_parts θ σ ω hσ hσ0 hω
  simpa only [Nat.cast_ofNat] using h

/-- The shear of `B`: its symmetric part with the trace taken out. It measures how the
bundle is squeezed out of shape. -/
noncomputable def shear (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ) - (B.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- The twist of `B`: its antisymmetric part. It measures how the bundle rotates. -/
noncomputable def twist (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (B - Bᵀ)

/-- Every `B` is the sum of its three parts. -/
theorem parts_sum (B : Matrix (Fin m) (Fin m) ℝ) :
    (B.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ) + shear B + twist B = B := by
  unfold shear twist
  module

/-- The shear is symmetric. -/
theorem shear_isSymm (B : Matrix (Fin m) (Fin m) ℝ) : (shear B).IsSymm := by
  unfold shear Matrix.IsSymm
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.transpose_one]
  rw [add_comm Bᵀ B]

/-- The shear has no trace. -/
theorem shear_trace (B : Matrix (Fin m) (Fin m) ℝ) (hm : m ≠ 0) : (shear B).trace = 0 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold shear
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- The twist is antisymmetric. -/
theorem twist_antisymm (B : Matrix (Fin m) (Fin m) ℝ) : (twist B)ᵀ = -twist B := by
  unfold twist
  simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
  module

/-- **Raychaudhuri's equation in its usual form.**
`θ' = -θ² / m - tr (σ σ) - tr (ω ω) - tr K`, where `σ` is the shear and `ω` the twist. The
shear term can only make the bundle narrow faster. -/
theorem raychaudhuri_usual_form (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) (hm : m ≠ 0) :
    HasDerivAt (expansion J J')
      (-(expansion J J' t ^ 2 / m)
        - (shear (deformation J J' t) * shear (deformation J J' t)).trace
        - (twist (deformation J J' t) * twist (deformation J J' t)).trace - (K t).trace) t := by
  have h1 := raychaudhuri J J' K t h hdet
  have h2 := trace_sq_of_parts (expansion J J' t) (shear (deformation J J' t))
    (twist (deformation J J' t)) (shear_isSymm _) (shear_trace _ hm) (twist_antisymm _)
  have h3 : (expansion J J' t / m) • (1 : Matrix (Fin m) (Fin m) ℝ)
      + shear (deformation J J' t) + twist (deformation J J' t) = deformation J J' t :=
    parts_sum _
  rw [h3] at h2
  rw [h2] at h1
  convert h1 using 1
  ring

/-- The same for a bundle with two sideways directions, as for light rays in our spacetime:
`θ' = -θ² / 2 - tr (σ σ) - tr (ω ω) - tr K`. -/
theorem raychaudhuri_two (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (expansion J J')
      (-(expansion J J' t ^ 2 / 2)
        - (shear (deformation J J' t) * shear (deformation J J' t)).trace
        - (twist (deformation J J' t) * twist (deformation J J' t)).trace - (K t).trace) t := by
  have h1 := raychaudhuri_usual_form J J' K t h hdet (by norm_num)
  convert h1 using 3

/-! ## Area -/

/-- **The area of the bundle.** For two sideways directions the area of the bundle is
`det J`. It changes at the rate `θ` times the area. -/
theorem area_rate (J J' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hJ : HasDerivAt J (J' t) t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (fun s => (J s).det) (expansion J J' t * (J t).det) t := by
  have e := (hasDerivAt_matrix_iff J (J' t) t).mp hJ
  have hd : HasDerivAt (fun s => J s 0 0 * J s 1 1 - J s 0 1 * J s 1 0)
      (J' t 0 0 * J t 1 1 + J t 0 0 * J' t 1 1 - (J' t 0 1 * J t 1 0 + J t 0 1 * J' t 1 0)) t :=
    ((e 0 0).fun_mul (e 1 1)).fun_sub ((e 0 1).fun_mul (e 1 0))
  have efun : (fun s => (J s).det) = fun s => J s 0 0 * J s 1 1 - J s 0 1 * J s 1 0 := by
    funext s
    rw [Matrix.det_fin_two]
  have hval : expansion J J' t * (J t).det
      = J' t 0 0 * J t 1 1 + J t 0 0 * J' t 1 1 - (J' t 0 1 * J t 1 0 + J t 0 1 * J' t 1 0) := by
    have hd2 : J t 0 0 * J t 1 1 - J t 0 1 * J t 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two]
      exact hdet
    unfold expansion deformation
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  rw [efun, hval]
  exact hd

/-! ## Focusing where the bundle is parallel -/

/-- Where `B = 0` the bundle is neither widening nor narrowing. -/
theorem expansion_eq_zero_of_parallel (J J' : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hpar : deformation J J' 0 = 0) : expansion J J' 0 = 0 := by
  simp [expansion, hpar]

/-- **Focusing.** Take a bundle that is parallel at `s = 0`, so `B = 0` there. Then at that
point `θ' = -tr K`. Curvature along the ray is the only thing that starts the rays
converging. -/
theorem focusing (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (h : Deviation J J' K 0)
    (hdet : (J 0).det ≠ 0) (hpar : deformation J J' 0 = 0) :
    HasDerivAt (expansion J J') (-(K 0).trace) 0 := by
  have h1 := raychaudhuri J J' K 0 h hdet
  rw [hpar] at h1
  simpa using h1

/-- The same as an estimate: near the point, `θ(s) = -ρ s` up to an error that is small
compared with `s`, where `ρ = tr K`. -/
theorem focusing_first_order (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (h : Deviation J J' K 0)
    (hdet : (J 0).det ≠ 0) (hpar : deformation J J' 0 = 0) :
    (fun s => expansion J J' s + (K 0).trace * s) =o[𝓝 0] fun s => s := by
  have h1 := hasDerivAt_iff_isLittleO.mp (focusing J J' K h hdet hpar)
  have h0 := expansion_eq_zero_of_parallel J J' hpar
  refine h1.congr (fun s => ?_) (fun s => ?_)
  · rw [h0]
    simp only [sub_zero, smul_eq_mul]
    ring
  · simp

/-- The bundle is still invertible, and so still obeys Raychaudhuri's equation, at all
points near one where it is invertible. So the expansion is continuous near that point. -/
theorem expansion_continuous_near (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), Deviation J J' K s) (hdet : (J 0).det ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (expansion J J') s := by
  have hJc : ContinuousAt J 0 := continuousAt_of_hasDerivAt h.self_of_nhds.velocity
  have hdc : ContinuousAt (fun s => (J s).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hJc
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), (J s).det ≠ 0 := hdc.eventually_ne hdet
  filter_upwards [h, hne] with s hs hds
  exact (raychaudhuri J J' K s hs hds).continuousAt

/-! ## The assumptions can be met -/

/-- An example. In a region where the tidal matrix is the identity, the bundle
`J s = cos s` obeys geodesic deviation at every `s`. -/
theorem example_bundle (t : ℝ) :
    Deviation (fun s => Real.cos s • (1 : Matrix (Fin m) (Fin m) ℝ))
      (fun s => (-Real.sin s) • (1 : Matrix (Fin m) (Fin m) ℝ)) (fun _ => 1) t := by
  constructor
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    simpa [Matrix.smul_apply] using
      (Real.hasDerivAt_cos t).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    simpa [Matrix.smul_apply] using
      ((Real.hasDerivAt_sin t).neg).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)

/-- The example bundle can be inverted at `s = 0` and is parallel there. So it meets every
assumption of `focusing`. -/
theorem example_bundle_parallel :
    ((fun s => Real.cos s • (1 : Matrix (Fin m) (Fin m) ℝ)) 0).det ≠ 0 ∧
    deformation (fun s => Real.cos s • (1 : Matrix (Fin m) (Fin m) ℝ))
      (fun s => (-Real.sin s) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 = 0 := by
  constructor
  · simp
  · simp [deformation]

/-- So `focusing` applies to the example. Its expansion starts to fall at the rate `m`, the
trace of its tidal matrix. -/
theorem example_bundle_focuses :
    HasDerivAt (expansion (fun s => Real.cos s • (1 : Matrix (Fin m) (Fin m) ℝ))
      (fun s => (-Real.sin s) • (1 : Matrix (Fin m) (Fin m) ℝ))) (-(m : ℝ)) 0 := by
  have h := focusing _ _ _ (example_bundle (m := m) 0) example_bundle_parallel.1
    example_bundle_parallel.2
  simpa using h

/-! ## Area and heat over a short stretch -/

/-- The area that a thin bundle gains over the stretch from `-ε` to `0`, for each unit of its
area: the integral of the expansion. -/
noncomputable def areaChange (θ : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ s in (-ε)..0, θ s

/-- The heat that crosses the horizon over the same stretch, for each unit of area. `κ` is
the surface gravity and `Tk s` is the flow of energy `T(k, k)` along the ray at `s`.

The flow is weighted by `-κ s`: this is the approximate boost Killing vector of the local
horizon, which vanishes at the point `s = 0`. So the heat is `-κ ∫ s T(k, k) ds`, the energy
measured by the boost that keeps the horizon. The weighting is Jacobson's choice and an input
of the argument; the derivation of Einstein's equation needs this choice. -/
noncomputable def heat (κ : ℝ) (Tk : ℝ → ℝ) (ε : ℝ) : ℝ := -κ * ∫ s in (-ε)..0, s * Tk s

/-- The limit behind both estimates. If `g` is continuous near `0`, then the integral of
`s g(s)` from `-ε` to `0` is `-g(0) ε² / 2` to leading order. -/
theorem integral_mul_limit (g : ℝ → ℝ) (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt g s) :
    Tendsto (fun ε => (∫ s in (-ε)..0, s * g s) / ε ^ 2) (𝓝[>] 0) (𝓝 (-(g 0) / 2)) := by
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.eventually_nhds_iff.mp hc
  have hg0 : ContinuousAt g 0 := hc.self_of_nhds
  rw [Metric.tendsto_nhds]
  intro c hc0
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hg0 (c / 2) (half_pos hc0)
  have hδ : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  obtain ⟨hε0, hεδ⟩ := hε
  have hεδ₀ : ε < δ₀ := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεδ₁ : ε < δ₁ := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hle : -ε ≤ 0 := by linarith
  have hgon : ContinuousOn g (Set.uIcc (-ε) 0) := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    refine (hcont ?_).continuousWithinAt
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hint1 : IntervalIntegrable (fun s => s * g s) volume (-ε) 0 :=
    (continuousOn_id.mul hgon).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => s * g 0) volume (-ε) 0 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have h1 : (∫ s in (-ε)..0, s * (g s - g 0))
      = (∫ s in (-ε)..0, s * g s) - ∫ s in (-ε)..0, s * g 0 := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    funext s
    ring
  have h2 : (∫ s in (-ε)..0, s * g 0) = -(g 0) * ε ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have hsplit : (∫ s in (-ε)..0, s * g s)
      = (∫ s in (-ε)..0, s * (g s - g 0)) + -(g 0) * ε ^ 2 / 2 := by
    rw [h1, h2]
    ring
  have hbound : |∫ s in (-ε)..0, s * (g s - g 0)| ≤ ε * (c / 2) * ε := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := 0)
      (C := ε * (c / 2)) (f := fun s => s * (g s - g 0)) (by
        intro s hs
        rw [Set.uIoc_of_le hle] at hs
        have hs1 : |s| ≤ ε := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2]
        have hs2 : |g s - g 0| ≤ c / 2 := by
          have hd : dist s 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero]
            exact lt_of_le_of_lt hs1 hεδ₁
          have := hclose hd
          rw [Real.dist_eq] at this
          exact this.le
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hs1 hs2 (abs_nonneg _) hε0.le)
    rw [Real.norm_eq_abs] at hb
    have he : |(0 : ℝ) - -ε| = ε := by
      rw [zero_sub, neg_neg, abs_of_pos hε0]
    rw [he] at hb
    exact hb
  have hε2 : 0 < ε ^ 2 := by positivity
  have hrew : (∫ s in (-ε)..0, s * g s) / ε ^ 2 - -(g 0) / 2
      = (∫ s in (-ε)..0, s * (g s - g 0)) / ε ^ 2 := by
    rw [hsplit]
    field_simp
    ring
  rw [Real.dist_eq, hrew, abs_div, abs_of_pos hε2, div_lt_iff₀ hε2]
  calc |∫ s in (-ε)..0, s * (g s - g 0)| ≤ ε * (c / 2) * ε := hbound
    _ < c * ε ^ 2 := by nlinarith

/-- **The area gained.** Let the expansion vanish at `0`, have the slope `-ρ` there, and be
continuous near `0`. Then the area gained over the stretch from `-ε` to `0` is `ρ ε² / 2`
to leading order. -/
theorem areaChange_limit (θ : ℝ → ℝ) (ρ : ℝ) (h0 : θ 0 = 0) (hd : HasDerivAt θ (-ρ) 0)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt θ s) :
    Tendsto (fun ε => areaChange θ ε / ε ^ 2) (𝓝[>] 0) (𝓝 (ρ / 2)) := by
  have hg : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (dslope θ 0) s := by
    filter_upwards [hc] with s hs
    by_cases h : s = 0
    · subst h
      exact continuousAt_dslope_same.mpr hd.differentiableAt
    · exact (continuousAt_dslope_of_ne h).mpr hs
  have hrep : ∀ s, θ s = s * dslope θ 0 s := by
    intro s
    have h := sub_smul_dslope θ 0 s
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hval : dslope θ 0 0 = -ρ := by
    rw [dslope_same, hd.deriv]
  have key := integral_mul_limit (dslope θ 0) hg
  rw [hval] at key
  have hfun : (fun ε => areaChange θ ε / ε ^ 2)
      = fun ε => (∫ s in (-ε)..0, s * dslope θ 0 s) / ε ^ 2 := by
    funext ε
    unfold areaChange
    congr 2
    funext s
    exact hrep s
  rw [hfun]
  have hlim : -(-ρ) / 2 = ρ / 2 := by ring
  rw [hlim] at key
  exact key

/-- **The heat that crosses.** If the flow of energy along the ray is continuous near `0`,
the heat over the stretch from `-ε` to `0` is `κ T(k, k) ε² / 2` to leading order. -/
theorem heat_limit (κ : ℝ) (Tk : ℝ → ℝ) (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt Tk s) :
    Tendsto (fun ε => heat κ Tk ε / ε ^ 2) (𝓝[>] 0) (𝓝 (κ * Tk 0 / 2)) := by
  have key := (integral_mul_limit Tk hc).const_mul (-κ)
  have hfun : (fun ε => heat κ Tk ε / ε ^ 2)
      = fun ε => -κ * ((∫ s in (-ε)..0, s * Tk s) / ε ^ 2) := by
    funext ε
    unfold heat
    ring
  have hlim : -κ * (-(Tk 0) / 2) = κ * Tk 0 / 2 := by ring
  rw [hfun, ← hlim]
  exact key

/-! ## The Clausius relation -/

/-- **From the Clausius relation to the light ray relation.** Suppose that over every short
stretch the heat that crosses equals the temperature `ħ κ / (2 π)` times the entropy gained,
and that the entropy gained is `η` times the area gained. Then at the point itself
`T(k, k) = (ħ η / (2 π)) ρ`, where `ρ` is the curvature along the ray.

The surface gravity `κ` cancels. So the result does not depend on which accelerating
observer is used. -/
theorem clausius_gives_light_ray_relation (θ Tk : ℝ → ℝ) (ρ κ hbar η : ℝ)
    (h0 : θ 0 = 0) (hd : HasDerivAt θ (-ρ) 0)
    (hθc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt θ s)
    (hTc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt Tk s) (hκ : κ ≠ 0)
    (hclausius : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ Tk ε = hbar * κ / (2 * Real.pi) * (η * areaChange θ ε)) :
    Tk 0 = hbar * η / (2 * Real.pi) * ρ := by
  have hA := ((areaChange_limit θ ρ h0 hd hθc).const_mul η).const_mul
    (hbar * κ / (2 * Real.pi))
  have hQ := heat_limit κ Tk hTc
  have heq : (fun ε => heat κ Tk ε / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => hbar * κ / (2 * Real.pi) * (η * (areaChange θ ε / ε ^ 2)) := by
    filter_upwards [hclausius] with ε hε
    rw [hε]
    ring
  have hlim := tendsto_nhds_unique (hQ.congr' heq) hA
  have hκ' : κ * (Tk 0 - hbar * η / (2 * Real.pi) * ρ) = 0 := by
    linear_combination 2 * hlim
  rcases mul_eq_zero.mp hκ' with h | h
  · exact absurd h hκ
  · linarith

/-- **With a quarter of the area.** If the entropy of a patch of horizon is its area divided
by `4 ħ G`, the light ray relation reads `8 π G T(k, k) = ρ`. Planck's constant has
cancelled. -/
theorem clausius_with_quarter_area (θ Tk : ℝ → ℝ) (ρ κ hbar G : ℝ)
    (h0 : θ 0 = 0) (hd : HasDerivAt θ (-ρ) 0)
    (hθc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt θ s)
    (hTc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt Tk s) (hκ : κ ≠ 0) (hh : hbar ≠ 0) (hG : G ≠ 0)
    (hclausius : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ Tk ε = hbar * κ / (2 * Real.pi) * (1 / (4 * hbar * G) * areaChange θ ε)) :
    8 * Real.pi * G * Tk 0 = ρ := by
  have h := clausius_gives_light_ray_relation θ Tk ρ κ hbar (1 / (4 * hbar * G)) h0 hd hθc hTc
    hκ hclausius
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]
  field_simp
  ring

/-- The Clausius relation can hold. Take the simplest bundle, with expansion `-ρ s`, and a
steady flow of energy `T₀`. If `T₀ = (ħ η / (2 π)) ρ` then the heat equals the temperature
times the entropy gained over every stretch, exactly. So the assumptions of
`clausius_gives_light_ray_relation` can be met. -/
theorem clausius_holds_in_linear_model (ρ κ hbar η T₀ : ℝ)
    (hrel : T₀ = hbar * η / (2 * Real.pi) * ρ) (ε : ℝ) :
    heat κ (fun _ => T₀) ε
      = hbar * κ / (2 * Real.pi) * (η * areaChange (fun s => -ρ * s) ε) := by
  unfold heat areaChange
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id,
    hrel]
  ring

/-! ## Every light ray at once: Einstein's equation up to one number -/

/-- The step that joins this file to `Horizon.lean`. If `8 π G T(k, k) = R(k, k)` on every
light ray, then `R + f g = 8 π G T` for one number `f`. -/
theorem light_ray_relations_give_einstein (Ric T : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : Ric.IsSymm) (hT : T.IsSymm) (G : ℝ)
    (h : ∀ k, IsLightRay k → 8 * Real.pi * G * quad T k = quad Ric k) :
    ∃ f : ℝ, Ric + f • eta = (8 * Real.pi * G) • T := by
  obtain ⟨f, hf⟩ := einstein_up_to_metric Ric T hR hT (8 * Real.pi * G)
    (fun k hk => (h k hk).symm)
  refine ⟨-f, ?_⟩
  rw [neg_smul, ← hf]
  abel

/-- **Clausius on every light ray gives Einstein's equation, up to one number.** Fix a point.
For every light ray `k` through it take a thin bundle with expansion `θ k` and energy flow
`Tk k`. Suppose each bundle is parallel at the point and is focused by the curvature along
its ray, `θ' = -R(k, k)`. Suppose the heat that crosses each bundle obeys the Clausius
relation, with the temperature `ħ κ / (2 π)` and the entropy `area / (4 ħ G)`.
Then `R + f g = 8 π G T` at that point, for one number `f`. -/
theorem clausius_on_every_light_ray_gives_einstein
    (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (hR : Ric.IsSymm) (hT : T.IsSymm)
    (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (θ Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (h0 : ∀ k, IsLightRay k → θ k 0 = 0)
    (hd : ∀ k, IsLightRay k → HasDerivAt (θ k) (-(quad Ric k)) 0)
    (hθc : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (θ k) s)
    (hT0 : ∀ k, IsLightRay k → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s)
    (hclausius : ∀ k, IsLightRay k → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ (Tk k) ε
        = hbar * κ / (2 * Real.pi) * (1 / (4 * hbar * G) * areaChange (θ k) ε)) :
    ∃ f : ℝ, Ric + f • eta = (8 * Real.pi * G) • T := by
  refine light_ray_relations_give_einstein Ric T hR hT G fun k hk => ?_
  have h := clausius_with_quarter_area (θ k) (Tk k) (quad Ric k) κ hbar G (h0 k hk) (hd k hk)
    (hθc k hk) (hTc k hk) hκ hh hG (hclausius k hk)
  rw [hT0 k hk] at h
  exact h

/-- The converse, in the simplest model. If `R + f g = 8 π G T` at a point, then for every
light ray the bundle with expansion `-R(k, k) s` and the steady energy flow `T(k, k)` obeys
the Clausius relation exactly. So the assumptions of
`clausius_on_every_light_ray_gives_einstein` can all be met. -/
theorem einstein_gives_clausius (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (f hbar G κ : ℝ)
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hE : Ric + f • eta = (8 * Real.pi * G) • T)
    (k : Fin 4 → ℝ) (hk : IsLightRay k) (ε : ℝ) :
    heat κ (fun _ => quad T k) ε
      = hbar * κ / (2 * Real.pi)
        * (1 / (4 * hbar * G) * areaChange (fun s => -(quad Ric k) * s) ε) := by
  have hrel : quad Ric k = 8 * Real.pi * G * quad T k := by
    refine light_ray_relation Ric T (8 * Real.pi * G) (-f) ?_ k hk
    rw [← hE, neg_smul]
    abel
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine clausius_holds_in_linear_model (quad Ric k) κ hbar (1 / (4 * hbar * G)) (quad T k) ?_ ε
  rw [hrel]
  field_simp
  ring

/-! ## The whole chain: from geodesic deviation to Einstein's equation, up to one number -/

/-- **The geometric half of Jacobson's argument.** Fix a point of spacetime, with curvature
`Ric` and energy and momentum `T` there. For every light ray `k` through the point take a
thin bundle of rays along `k`, and suppose:

* the bundle obeys geodesic deviation near the point, with tidal matrix `K k`;
* at the point the bundle can be inverted and is parallel, so it is in equilibrium there;
* the trace of the tidal matrix at the point is the curvature along the ray, `R(k, k)`;
* the energy that flows along the ray is `T(k, k)` at the point and is continuous near it;
* over every short stretch that ends at the point, the heat that crosses equals the horizon
  temperature `ħ κ / (2 π)` times the entropy gained, which is the area gained divided by
  `4 ħ G`.

Then `R + f g = 8 π G T` at that point, for one number `f`. This is Einstein's equation up
to that number.

The third hypothesis, `htidal`, is derived in `jacobson_geometric_half_of_riemann` from the
form of the tidal matrix, `K = R(e_a, k, e_b, k)` in a screen of the ray. -/
theorem jacobson_geometric_half
    (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (hR : Ric.IsSymm) (hT : T.IsSymm)
    (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (hdev : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s)
    (hdet : ∀ k, IsLightRay k → (J k 0).det ≠ 0)
    (hpar : ∀ k, IsLightRay k → deformation (J k) (J' k) 0 = 0)
    (htidal : ∀ k, IsLightRay k → (K k 0).trace = quad Ric k)
    (hflux : ∀ k, IsLightRay k → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s)
    (hclausius : ∀ k, IsLightRay k → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
        * (1 / (4 * hbar * G) * areaChange (expansion (J k) (J' k)) ε)) :
    ∃ f : ℝ, Ric + f • eta = (8 * Real.pi * G) • T := by
  refine clausius_on_every_light_ray_gives_einstein Ric T hR hT hbar G κ hh hG hκ
    (fun k => expansion (J k) (J' k)) Tk ?_ ?_ ?_ hflux hTc hclausius
  · intro k hk
    exact expansion_eq_zero_of_parallel _ _ (hpar k hk)
  · intro k hk
    have h := focusing (J k) (J' k) (K k) (hdev k hk).self_of_nhds (hdet k hk) (hpar k hk)
    rw [htidal k hk] at h
    exact h
  · intro k hk
    exact expansion_continuous_near (J k) (J' k) (K k) (hdev k hk) (hdet k hk)

/-! ## A model in which every assumption holds -/

/-- A model bundle with two sideways directions. Its expansion is exactly `-ρ s`. -/
noncomputable def modelJ (ρ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-ρ * s ^ 2 / 4) • 1

/-- The rate of change of the model bundle. -/
noncomputable def modelJ' (ρ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-ρ * s / 2 * Real.exp (-ρ * s ^ 2 / 4)) • 1

/-- The tidal matrix that the model bundle needs. Its trace at `s = 0` is `ρ`. -/
noncomputable def modelK (ρ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ρ / 2 - ρ ^ 2 * s ^ 2 / 4) • 1

/-- The model bundle obeys geodesic deviation at every `s`. -/
theorem model_deviation (ρ t : ℝ) : Deviation (modelJ ρ) (modelJ' ρ) (modelK ρ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -ρ * s ^ 2 / 4) (-ρ * t / 2) t := by
    have h := (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul (-ρ)).div_const 4
    have e1 : (fun s : ℝ => -ρ * s ^ 2 / 4) = fun y => -ρ * (y * y) / 4 := by
      funext s
      ring
    rw [e1]
    exact h.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-ρ * s ^ 2 / 4))
      (-ρ * t / 2 * Real.exp (-ρ * t ^ 2 / 4)) t :=
    h1.exp.congr_deriv (by ring)
  have hlin : HasDerivAt (fun s : ℝ => -ρ * s / 2) (-ρ / 2) t :=
    (((hasDerivAt_id' t).const_mul (-ρ)).div_const 2).congr_deriv (by ring)
  constructor
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    exact hexp.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    have h := (hlin.fun_mul hexp).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    have e2 : (-(modelK ρ t * modelJ ρ t)) i j
        = (-ρ / 2 * Real.exp (-ρ * t ^ 2 / 4)
            + -ρ * t / 2 * (-ρ * t / 2 * Real.exp (-ρ * t ^ 2 / 4)))
          * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      simp only [modelK, modelJ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e2]
    exact h

/-- The inverse of the model bundle. -/
theorem model_inv (ρ s : ℝ) : (modelJ ρ s)⁻¹ = (Real.exp (-ρ * s ^ 2 / 4))⁻¹ • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  simp [modelJ, smul_smul, Real.exp_ne_zero]

/-- The model bundle can be inverted at `s = 0`. -/
theorem model_det (ρ : ℝ) : (modelJ ρ 0).det ≠ 0 := by
  simp [modelJ]

/-- The model bundle is parallel at `s = 0`. -/
theorem model_parallel (ρ : ℝ) : deformation (modelJ ρ) (modelJ' ρ) 0 = 0 := by
  simp [deformation, modelJ']

/-- The trace of the model's tidal matrix at `s = 0` is `ρ`. -/
theorem model_tidal (ρ : ℝ) : (modelK ρ 0).trace = ρ := by
  simp [modelK, Matrix.trace_smul]

/-- The expansion of the model bundle is exactly `-ρ s`. -/
theorem model_expansion (ρ s : ℝ) : expansion (modelJ ρ) (modelJ' ρ) s = -ρ * s := by
  have he : Real.exp (-ρ * s ^ 2 / 4) ≠ 0 := Real.exp_ne_zero _
  unfold expansion deformation
  rw [model_inv]
  simp only [modelJ', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- **Every assumption of `jacobson_geometric_half` can be met.** Suppose `R + f g = 8 π G T`
at a point. Then there are bundles and energy flows, one for each light ray, that meet all
seven assumptions of `jacobson_geometric_half`. The bundles are the model bundles with
`ρ = R(k, k)`, and the flows are steady, equal to `T(k, k)`.

So the theorem is not empty, and its assumptions hold exactly in the situations where its
conclusion does. -/
theorem jacobson_assumptions_can_hold (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (f hbar G κ : ℝ)
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hE : Ric + f • eta = (8 * Real.pi * G) • T) :
    ∃ (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s) ∧
      (∀ k, IsLightRay k → (J k 0).det ≠ 0) ∧
      (∀ k, IsLightRay k → deformation (J k) (J' k) 0 = 0) ∧
      (∀ k, IsLightRay k → (K k 0).trace = quad Ric k) ∧
      (∀ k, IsLightRay k → Tk k 0 = quad T k) ∧
      (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s) ∧
      (∀ k, IsLightRay k → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
          * (1 / (4 * hbar * G) * areaChange (expansion (J k) (J' k)) ε)) := by
  refine ⟨fun k => modelJ (quad Ric k), fun k => modelJ' (quad Ric k),
    fun k => modelK (quad Ric k), fun k _ => quad T k,
    fun k _ => Eventually.of_forall fun s => model_deviation _ s, fun k _ => model_det _,
    fun k _ => model_parallel _, fun k _ => model_tidal _, fun k _ => rfl,
    fun k _ => Eventually.of_forall fun s => continuousAt_const,
    fun k hk => Eventually.of_forall fun ε => ?_⟩
  have hfun : expansion (modelJ (quad Ric k)) (modelJ' (quad Ric k))
      = fun s => -(quad Ric k) * s := by
    funext s
    exact model_expansion _ s
  show heat κ (fun _ => quad T k) ε = hbar * κ / (2 * Real.pi)
    * (1 / (4 * hbar * G)
      * areaChange (expansion (modelJ (quad Ric k)) (modelJ' (quad Ric k))) ε)
  rw [hfun]
  exact einstein_gives_clausius Ric T f hbar G κ hh hG hE k hk ε

/-! ## The true area of the bundle -/

/-- **The true area changes by the same amount.** `areaChange` is the integral of the
expansion, which is the change of area for each unit of area, to leading order. This theorem
checks it against the true area `det J` of a bundle that is parallel at the point. Over the
stretch from `-ε` to `0` the true area grows by `ρ ε² / 2` times the area, to leading order,
with `ρ = tr K`. -/
theorem true_area_limit (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), Deviation J J' K s) (hdet : (J 0).det ≠ 0)
    (hpar : deformation J J' 0 = 0) :
    Tendsto (fun ε => ((J 0).det - (J (-ε)).det) / ε ^ 2) (𝓝[>] 0)
      (𝓝 ((K 0).trace * (J 0).det / 2)) := by
  have hJc : ContinuousAt J 0 := continuousAt_of_hasDerivAt h.self_of_nhds.velocity
  have hdc : ContinuousAt (fun s => (J s).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hJc
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), (J s).det ≠ 0 := hdc.eventually_ne hdet
  have hrate : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (J s).det) (expansion J J' s * (J s).det) s := by
    filter_upwards [h, hne] with s hs hds
    exact area_rate J J' s hs.velocity hds
  have hθ0 : expansion J J' 0 = 0 := expansion_eq_zero_of_parallel J J' hpar
  have hφ0 : (fun s => expansion J J' s * (J s).det) 0 = 0 := by
    show expansion J J' 0 * (J 0).det = 0
    rw [hθ0, zero_mul]
  have hφd : HasDerivAt (fun s => expansion J J' s * (J s).det)
      (-((K 0).trace * (J 0).det)) 0 := by
    have h1 := (focusing J J' K h.self_of_nhds hdet hpar).fun_mul hrate.self_of_nhds
    have e : -(K 0).trace * (J 0).det + expansion J J' 0 * (expansion J J' 0 * (J 0).det)
        = -((K 0).trace * (J 0).det) := by
      rw [hθ0]
      ring
    rw [e] at h1
    exact h1
  have hφc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (fun s => expansion J J' s * (J s).det) s := by
    filter_upwards [expansion_continuous_near J J' K h hdet, hrate] with s hs1 hs2
    exact hs1.mul hs2.continuousAt
  have key := areaChange_limit (fun s => expansion J J' s * (J s).det)
    ((K 0).trace * (J 0).det) hφ0 hφd hφc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hrate.and hφc)
  have heq : (fun ε => areaChange (fun s => expansion J J' s * (J s).det) ε / ε ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)] fun ε => ((J 0).det - (J (-ε)).det) / ε ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    obtain ⟨hε0, hεδ⟩ := hε
    have hle : -ε ≤ 0 := by linarith
    have hin : ∀ x ∈ Set.uIcc (-ε) 0, dist x 0 < δ := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hftc : (∫ s in (-ε)..0, expansion J J' s * (J s).det) = (J 0).det - (J (-ε)).det :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hball (hin x hx)).1)
        (ContinuousOn.intervalIntegrable fun x hx => (hball (hin x hx)).2.continuousWithinAt)
    unfold areaChange
    rw [hftc]
  exact key.congr' heq

/-! ## The trace of the tidal matrix is the curvature along the ray, for every light ray -/

/-- The product `x · y` of two spacetime vectors, with the metric `eta`. -/
def mdot (x y : Fin 4 → ℝ) : ℝ := x ⬝ᵥ (eta *ᵥ y)

/-- **A screen for a light ray.** For the light ray `k`, a second light ray `l` with
`k · l = -1`, and two unit vectors `e 0`, `e 1` across both rays and across each other. The
two vectors `e` span the sideways directions in which a thin bundle along `k` spreads. -/
structure ScreenFrame (k l : Fin 4 → ℝ) (e : Fin 2 → Fin 4 → ℝ) : Prop where
  kk : mdot k k = 0
  ll : mdot l l = 0
  kl : mdot k l = -1
  ke : ∀ a, mdot k (e a) = 0
  le : ∀ a, mdot l (e a) = 0
  ee : ∀ a b, mdot (e a) (e b) = if a = b then 1 else 0

/-- The curvature seen along `k`: `R(·, k, ·, k)`, for a tensor `Rm` with four slots. -/
def tidalForm (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) (μ ρ : Fin 4) : ℝ :=
  ∑ ν, ∑ σ, Rm μ ν ρ σ * k ν * k σ

/-- **The tidal matrix of a screen**, `K_ab = R(e_a, k, e_b, k)`. This is the matrix that
geodesic deviation puts in `J'' = -K J` when the separations are measured along the
screen. -/
def screenTidal (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ)
    (e : Fin 2 → Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∑ μ, ∑ ρ, e a μ * e b ρ * tidalForm Rm k μ ρ

/-- **The Ricci tensor** of a tensor `Rm` with four slots: the trace over the first and the
third slot, `R_{νσ} = Σ η^{μρ} R_{μνρσ}`. The metric is its own inverse. -/
def ricciOf (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν σ => ∑ μ, ∑ ρ, eta μ ρ * Rm μ ν ρ σ

/-- The metric squares to one. -/
theorem eta_mul_eta : eta * eta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The metric from a screen.** If `k, l, e 0, e 1` form a screen, the metric is
`-(k lᵀ + l kᵀ) + e₀ e₀ᵀ + e₁ e₁ᵀ`. -/
theorem ScreenFrame.metric_eq {k l : Fin 4 → ℝ} {e : Fin 2 → Fin 4 → ℝ}
    (h : ScreenFrame k l e) (μ ρ : Fin 4) :
    eta μ ρ = -(k μ * l ρ + l μ * k ρ) + e 0 μ * e 0 ρ + e 1 μ * e 1 ρ := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ i => ![k, l, e 0, e 1] i μ
  let G : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hsym : ∀ x y, mdot x y = mdot y x := by
    intro x y
    simp [mdot, dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta]
    ring
  have hgram : Mᵀ * eta * M = G := by
    have e00 := h.ee 0 0
    have e01 := h.ee 0 1
    have e10 := h.ee 1 0
    have e11 := h.ee 1 1
    have k0 := h.ke 0
    have k1 := h.ke 1
    have l0 := h.le 0
    have l1 := h.le 1
    have hlk : mdot l k = -1 := by rw [hsym]; exact h.kl
    simp only [ite_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff] at e00 e01 e10 e11
    ext i j
    have hentry : (Mᵀ * eta * M) i j = mdot (![k, l, e 0, e 1] i) (![k, l, e 0, e 1] j) := by
      simp [M, mdot, Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [hentry]
    have k0' : mdot (e 0) k = 0 := by rw [hsym]; exact k0
    have k1' : mdot (e 1) k = 0 := by rw [hsym]; exact k1
    have l0' : mdot (e 0) l = 0 := by rw [hsym]; exact l0
    have l1' : mdot (e 1) l = 0 := by rw [hsym]; exact l1
    fin_cases i <;> fin_cases j <;>
      simp [G, h.kk, h.kl, h.ll, hlk, k0, k1, l0, l1, k0', k1', l0', l1', e00, e01, e10, e11]
  have hG : G * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_four]
  have hleft : (G * Mᵀ * eta) * M = 1 := by
    rw [Matrix.mul_assoc G, Matrix.mul_assoc G, hgram, hG]
  have hright : M * (G * Mᵀ * eta) = 1 := mul_eq_one_comm.mp hleft
  have hfinal : M * G * Mᵀ = eta := by
    calc M * G * Mᵀ = M * G * Mᵀ * (eta * eta) := by rw [eta_mul_eta, Matrix.mul_one]
      _ = (M * (G * Mᵀ * eta)) * eta := by simp only [Matrix.mul_assoc]
      _ = eta := by rw [hright, Matrix.one_mul]
  rw [← hfinal]
  simp [M, G, Function.swap, Matrix.mul_apply, Fin.sum_univ_four]

/-- A form with two slots, from the tidal form: `x, z ↦ R(x, k, z, k)`. -/
def tidalPair (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k x z : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ρ, x μ * z ρ * tidalForm Rm k μ ρ

/-- A tensor that changes sign when its first two slots are swapped gives zero when both are
filled with the same vector. -/
theorem contract_first_pair (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, Rm b a c d = -Rm a b c d) (k : Fin 4 → ℝ) (ρ σ : Fin 4) :
    ∑ μ, ∑ ν, k μ * k ν * Rm μ ν ρ σ = 0 := by
  have hs : ∑ μ, ∑ ν, k μ * k ν * Rm μ ν ρ σ = ∑ μ, ∑ ν, k ν * k μ * Rm ν μ ρ σ :=
    Finset.sum_comm
  have hn : ∑ μ, ∑ ν, k ν * k μ * Rm ν μ ρ σ = -∑ μ, ∑ ν, k μ * k ν * Rm μ ν ρ σ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [h1 μ ν]
    ring
  linarith

/-- The same for the last two slots. -/
theorem contract_last_pair (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h2 : ∀ a b c d, Rm a b d c = -Rm a b c d) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ ρ, ∑ σ, k ρ * k σ * Rm μ ν ρ σ = 0 := by
  have hs : ∑ ρ, ∑ σ, k ρ * k σ * Rm μ ν ρ σ = ∑ ρ, ∑ σ, k σ * k ρ * Rm μ ν σ ρ :=
    Finset.sum_comm
  have hn : ∑ ρ, ∑ σ, k σ * k ρ * Rm μ ν σ ρ = -∑ ρ, ∑ σ, k ρ * k σ * Rm μ ν ρ σ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h2 μ ν ρ σ]
    ring
  linarith

/-- `R(k, k, z, k) = 0`. -/
theorem tidalPair_left (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, Rm b a c d = -Rm a b c d) (k z : Fin 4 → ℝ) : tidalPair Rm k k z = 0 := by
  have e : tidalPair Rm k k z = ∑ ρ, ∑ σ, z ρ * k σ * ∑ μ, ∑ ν, k μ * k ν * Rm μ ν ρ σ := by
    simp only [tidalPair, tidalForm, Fin.sum_univ_four]
    ring
  rw [e]
  simp [contract_first_pair Rm h1]

/-- `R(x, k, k, k) = 0`. -/
theorem tidalPair_right (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h2 : ∀ a b c d, Rm a b d c = -Rm a b c d) (k x : Fin 4 → ℝ) : tidalPair Rm k x k = 0 := by
  have e : tidalPair Rm k x k = ∑ μ, ∑ ν, x μ * k ν * ∑ ρ, ∑ σ, k ρ * k σ * Rm μ ν ρ σ := by
    simp only [tidalPair, tidalForm, Fin.sum_univ_four]
    ring
  rw [e]
  simp [contract_last_pair Rm h2]

/-- **The trace of the tidal matrix is the curvature along the ray, for every light ray.**
Let `Rm` be a tensor with four slots that changes sign when the first two or the last two
slots are swapped, as the Riemann tensor does. For every light ray `k` with a screen, the
trace of the tidal matrix `R(e_a, k, e_b, k)` is `R(k, k)`, the Ricci tensor on the ray. This
is the identity behind `htidal` in `jacobson_geometric_half`. -/
theorem screen_trace_eq_ricci (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, Rm b a c d = -Rm a b c d) (h2 : ∀ a b c d, Rm a b d c = -Rm a b c d)
    {k l : Fin 4 → ℝ} {e : Fin 2 → Fin 4 → ℝ} (hf : ScreenFrame k l e) :
    (screenTidal Rm k e).trace = quad (ricciOf Rm) k := by
  have hq : quad (ricciOf Rm) k = ∑ μ, ∑ ρ, eta μ ρ * tidalForm Rm k μ ρ := by
    simp only [quad, ricciOf, tidalForm, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_four]
    ring
  have hsplit : ∑ μ, ∑ ρ, eta μ ρ * tidalForm Rm k μ ρ
      = -(tidalPair Rm k k l + tidalPair Rm k l k) + tidalPair Rm k (e 0) (e 0)
        + tidalPair Rm k (e 1) (e 1) := by
    simp only [hf.metric_eq, tidalPair]
    simp only [Fin.sum_univ_four]
    ring
  rw [hq, hsplit, tidalPair_left Rm h1, tidalPair_right Rm h2]
  simp [Matrix.trace, screenTidal, tidalPair, Fin.sum_univ_two]

/-- The product of two spacetime vectors, written out. -/
theorem mdot_eq (x y : Fin 4 → ℝ) :
    mdot x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [mdot, dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta]

/-- **Every light ray has a screen.** For every light ray `k ≠ 0` there are a second light
ray `l` and two unit vectors `e` that form a screen. So the hypothesis `ScreenFrame` of
`jacobson_geometric_half_of_riemann` can be met on every light ray. -/
theorem exists_screenFrame {k : Fin 4 → ℝ} (hk : IsLightRay k) (h0 : k ≠ 0) :
    ∃ l e, ScreenFrame k l e := by
  have hk' : k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    have := hk
    unfold IsLightRay quad at this
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta] at this
    linarith
  have hk0 : k 0 ≠ 0 := by
    intro h
    apply h0
    have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    funext i
    fin_cases i <;> simp [h, h1, h2, h3]
  have hk0sq : k 0 ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  set l : Fin 4 → ℝ := (1 / (2 * k 0 ^ 2)) • ![k 0, -k 1, -k 2, -k 3] with hl
  have kk : mdot k k = 0 := by rw [mdot_eq]; linarith
  have ll : mdot l l = 0 := by
    rw [mdot_eq]
    simp [hl]
    field_simp
    linarith
  have kl : mdot k l = -1 := by
    rw [mdot_eq]
    simp [hl]
    field_simp
    linarith
  by_cases hρ : k 1 ^ 2 + k 2 ^ 2 = 0
  · have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
    have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
    refine ⟨l, ![![0, 1, 0, 0], ![0, 0, 1, 0]], ⟨kk, ll, kl, ?_, ?_, ?_⟩⟩
    · intro a
      fin_cases a <;> simp [mdot_eq, h1, h2]
    · intro a
      fin_cases a <;> simp [mdot_eq, hl, h1, h2]
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [mdot_eq]
  · have hρpos : 0 < k 1 ^ 2 + k 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hρ)
    set ρ := Real.sqrt (k 1 ^ 2 + k 2 ^ 2) with hρdef
    set r := Real.sqrt (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) with hrdef
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 hρpos
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hρ2 : ρ ^ 2 = k 1 ^ 2 + k 2 ^ 2 := Real.sq_sqrt hρpos.le
    have hr2 : r ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨l, ![![0, -k 2 / ρ, k 1 / ρ, 0],
      ![0, k 1 * k 3 / (ρ * r), k 2 * k 3 / (ρ * r), -ρ / r]], ⟨kk, ll, kl, ?_, ?_, ?_⟩⟩
    · intro a
      fin_cases a <;> simp [mdot_eq] <;> field_simp <;>
        first | ring1 | linear_combination k 3 * hρ2 | linear_combination -(k 3) * hρ2
    · intro a
      fin_cases a <;> simp [mdot_eq, hl] <;> field_simp <;>
        first | ring1 | linear_combination k 3 * hρ2
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [mdot_eq] <;> field_simp <;> ring_nf <;>
        nlinarith [hρ2, hr2]

/-- **The geometric half of Jacobson's argument, with the tidal trace derived.** The same as
`jacobson_geometric_half`, with one change. The hypothesis `htidal`, that the trace of the
tidal matrix is `R(k, k)`, is replaced by what geodesic deviation says the tidal matrix is:
at the point, `K = R(e_a, k, e_b, k)` in a screen of the ray, for a curvature tensor `Rm`
that changes sign when either pair of slots is swapped and whose Ricci tensor is `Ric`.
`screen_trace_eq_ricci` then gives the trace on every light ray. The bundles are needed only
for light rays `k ≠ 0`. `GravityLinks.jacobson_from_screen` makes the same join through
`LightSheets.screen_trace`; this proof is self-contained and asks only that `Rm` change sign
when either pair of slots is swapped. -/
theorem jacobson_geometric_half_of_riemann
    (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (hR : Ric.IsSymm) (hT : T.IsSymm)
    (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, Rm b a c d = -Rm a b c d) (h2 : ∀ a b c d, Rm a b d c = -Rm a b c d)
    (hRic : Ric = ricciOf Rm)
    (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (hdev : ∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s)
    (hdet : ∀ k, IsLightRay k → k ≠ 0 → (J k 0).det ≠ 0)
    (hpar : ∀ k, IsLightRay k → k ≠ 0 → deformation (J k) (J' k) 0 = 0)
    (hscreen : ∀ k, IsLightRay k → k ≠ 0 →
      ∃ l e, ScreenFrame k l e ∧ K k 0 = screenTidal Rm k e)
    (hflux : ∀ k, IsLightRay k → k ≠ 0 → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s)
    (hclausius : ∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
        * (1 / (4 * hbar * G) * areaChange (expansion (J k) (J' k)) ε)) :
    ∃ f : ℝ, Ric + f • eta = (8 * Real.pi * G) • T := by
  refine light_ray_relations_give_einstein Ric T hR hT G fun k hk => ?_
  by_cases h0 : k = 0
  · subst h0
    simp [quad]
  have htid : (K k 0).trace = quad Ric k := by
    obtain ⟨l, e, hf, hKe⟩ := hscreen k hk h0
    rw [hKe, hRic]
    exact screen_trace_eq_ricci Rm h1 h2 hf
  have hfoc := focusing (J k) (J' k) (K k) (hdev k hk h0).self_of_nhds (hdet k hk h0)
    (hpar k hk h0)
  rw [htid] at hfoc
  have h := clausius_with_quarter_area (expansion (J k) (J' k)) (Tk k) (quad Ric k) κ hbar G
    (expansion_eq_zero_of_parallel _ _ (hpar k hk h0)) hfoc
    (expansion_continuous_near (J k) (J' k) (K k) (hdev k hk h0) (hdet k hk h0))
    (hTc k hk h0) hκ hh hG (hclausius k hk h0)
  rw [hflux k hk h0] at h
  exact h

/-- **The assumptions of `jacobson_geometric_half_of_riemann` can all hold at once.** In flat
spacetime, with no curvature and no energy, every light ray has a screen
(`exists_screenFrame`), the model bundles with `ρ = 0` obey geodesic deviation, and the
Clausius relation holds with no heat and no change of area. -/
theorem jacobson_riemann_assumptions_can_hold (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) :
    ∃ (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ s in 𝓝 (0 : ℝ), Deviation (J k) (J' k) (K k) s) ∧
      (∀ k, IsLightRay k → k ≠ 0 → (J k 0).det ≠ 0) ∧
      (∀ k, IsLightRay k → k ≠ 0 → deformation (J k) (J' k) 0 = 0) ∧
      (∀ k, IsLightRay k → k ≠ 0 →
        ∃ l e, ScreenFrame k l e ∧ K k 0 = screenTidal (fun _ _ _ _ => 0) k e) ∧
      (∀ k, IsLightRay k → k ≠ 0 → Tk k 0 = quad 0 k) ∧
      (∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s) ∧
      (∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
          * (1 / (4 * hbar * G) * areaChange (expansion (J k) (J' k)) ε)) := by
  refine ⟨fun _ => modelJ 0, fun _ => modelJ' 0, fun _ => modelK 0, fun _ _ => 0,
    fun k _ _ => Eventually.of_forall fun s => model_deviation 0 s, fun k _ _ => model_det 0,
    fun k _ _ => model_parallel 0, fun k hk h0 => ?_, fun k _ _ => by simp [quad],
    fun k _ _ => Eventually.of_forall fun s => continuousAt_const,
    fun k hk _ => Eventually.of_forall fun ε => ?_⟩
  · obtain ⟨l, e, hf⟩ := exists_screenFrame hk h0
    refine ⟨l, e, hf, ?_⟩
    ext a b
    simp [modelK, screenTidal, tidalForm]
  · have hfun : expansion (modelJ 0) (modelJ' 0) = fun s => -(quad 0 k) * s := by
      funext s
      rw [model_expansion]
      simp [quad]
    rw [hfun]
    have hE : (0 : Matrix (Fin 4) (Fin 4) ℝ) + (0 : ℝ) • eta = (8 * Real.pi * G) • 0 := by
      simp
    have := einstein_gives_clausius 0 0 0 hbar G κ hh hG hE k hk ε
    simpa [quad] using this

end Theory.Raychaudhuri
