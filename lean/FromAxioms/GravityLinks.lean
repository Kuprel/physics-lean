import FromAxioms.LightSheets
import FromAxioms.Schwarzschild
import FromAxioms.Edge

/-!
# Arrows of the proof map: light rays and black holes

An arrow of the proof map says that one box is used to get the next. Each theorem below applies
a result proved for an earlier box and uses it to establish a claim of a later box. Extra
physical hypotheses, where a theorem needs them, are named and explained in its docstring.

* `jacobson_from_screen` closes the arrow from the curvature seen by a light ray to Jacobson's
  argument. `jacobson_geometric_half` took the trace of the tidal matrix on every light ray to
  be `R(k, k)`. Here the tidal matrix is the one seen in a frame adapted to the ray, every light
  ray has such a frame (`adapted_frame`), and `screen_trace` in that frame gives the trace.
  `jacobson_from_screen_assumptions_can_hold` shows that all its hypotheses can hold at once.
* `hawking_temperature_from_horizon` and `horizon_rate_is_unruh_temperature` close the arrow
  from Schwarzschild's black hole to its temperature. The rate at which the horizon generator
  is carried into itself, read off the connection of the solution, is the surface gravity that
  `hawking_temperature` and `black_hole_temperature_is_horizon_temperature` take.
* `probe_horizon_inside` and `probe_horizon_area_inside` close the arrow from Schwarzschild's
  black hole to the smallest length. The radius where the lapse of the probe's solution
  vanishes, and the area of the sphere there, are the ones in `smallest_length`.
-/

namespace FromAxioms.GravityLinks

open Matrix
open FromAxioms.Horizon (eta quad IsLightRay lightRay_vec)
open FromAxioms.LightSheets (Tensor ray tidal contraction RiemannSymmetries screen_trace)

/-! ## The curvature seen by a light ray, then Jacobson's argument -/

section Screen

/-- A tensor with four lower indices written in a new frame: `R'(a, b, c, e)` is `R` applied
to the frame vectors `a, b, c, e`, where column `a` of `L` holds frame vector `a`. -/
def frameChange (L : Matrix (Fin 4) (Fin 4) ℝ) (R : Tensor) : Tensor :=
  fun a b c e => ∑ p, ∑ q, ∑ r, ∑ s, L p a * L q b * L r c * L s e * R p q r s

/-- Two pairs of sums trade places. -/
theorem sum_swap_pairs (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := by
  calc ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The two middle sums trade places. -/
theorem sum_swap_mid (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The symmetries of the Riemann tensor hold in every frame. -/
theorem frameChange_symmetries (L : Matrix (Fin 4) (Fin 4) ℝ) {R : Tensor}
    (h : RiemannSymmetries R) : RiemannSymmetries (frameChange L R) := by
  constructor
  · intro a b c e
    simp only [frameChange]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [h.skew q p r s]
    ring
  · intro a b c e
    simp only [frameChange]
    rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [h.pair p q r s]
    ring

/-- The Ricci contraction as a double sum with the metric. -/
theorem contraction_apply (R : Tensor) (b e : Fin 4) :
    contraction R b e = ∑ p, ∑ r, eta p r * R p b r e := by
  simp [contraction, eta, Fin.sum_univ_four]

/-- The Ricci contraction of a tensor with the symmetries of the Riemann tensor is symmetric. -/
theorem contraction_symm {R : Tensor} (h : RiemannSymmetries R) : (contraction R).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [contraction, Matrix.of_apply]
  rw [h.pair 0 j 0 i, h.pair 1 j 1 i, h.pair 2 j 2 i, h.pair 3 j 3 i]

/-- **The Ricci contraction does not depend on the frame.** For a Lorentz matrix `L`, that is
`L η Lᵀ = η`, the contraction of the tensor in the new frame is the old contraction with its
two slots fed the new frame vectors. -/
theorem contraction_frameChange (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L * eta * Lᵀ = eta)
    (R : Tensor) : contraction (frameChange L R) = Lᵀ * contraction R * L := by
  have hpr : ∀ p r, ∑ c, ∑ a, L p a * eta a c * L r c = eta p r := by
    intro p r
    have h := congrFun (congrFun hL p) r
    simpa [Matrix.mul_apply, Finset.sum_mul] using h
  ext b e
  have h1 : contraction (frameChange L R) b e = ∑ a, ∑ c, ∑ p, ∑ q, ∑ r, ∑ s,
      eta a c * (L p a * L q b * L r c * L s e * R p q r s) := by
    simp only [contraction_apply, frameChange, Finset.mul_sum]
  have h2 : ∑ a, ∑ c, ∑ p, ∑ q, ∑ r, ∑ s,
      eta a c * (L p a * L q b * L r c * L s e * R p q r s)
      = ∑ q, ∑ s, ∑ p, ∑ r, ∑ a, ∑ c,
      eta a c * (L p a * L q b * L r c * L s e * R p q r s) := by
    calc _ = ∑ a, ∑ c, ∑ q, ∑ s, ∑ p, ∑ r,
          eta a c * (L p a * L q b * L r c * L s e * R p q r s) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            (sum_swap_mid _).trans (sum_swap_pairs _)
      _ = ∑ q, ∑ s, ∑ a, ∑ c, ∑ p, ∑ r,
          eta a c * (L p a * L q b * L r c * L s e * R p q r s) := sum_swap_pairs _
      _ = _ := Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
          sum_swap_pairs _
  have h3 : ∀ q s p r, ∑ a, ∑ c, eta a c * (L p a * L q b * L r c * L s e * R p q r s)
      = L q b * L s e * (eta p r * R p q r s) := by
    intro q s p r
    rw [← hpr p r]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have h4 : (Lᵀ * contraction R * L) b e
      = ∑ q, ∑ s, ∑ p, ∑ r, L q b * L s e * (eta p r * R p q r s) := by
    simp only [Matrix.mul_apply, transpose_apply, contraction_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [h1, h2, h4]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => h3 q s p r

/-- A form evaluated after a change of frame. -/
theorem quad_frame (L C : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    quad (Lᵀ * C * L) v = quad C (L *ᵥ v) := by
  unfold quad
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- A form is quadratic in its direction. -/
theorem quad_smul (C : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : Fin 4 → ℝ) :
    quad C (c • v) = c ^ 2 * quad C v := by
  simp only [quad, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **The screen trace in any frame adapted to a light ray.** Let `L` be a Lorentz matrix
whose first two frame vectors add up to `k / c`, so that the light ray `k` is `c` times the ray
`(1, 1, 0, 0)` of the new frame. The tidal matrix of `k` on the two remaining frame vectors is
`c²` times the tidal matrix of `LightSheets` in the new frame. By `screen_trace` its trace is
the Ricci contraction on `k`. -/
theorem adapted_screen_trace {R : Tensor} (h : RiemannSymmetries R)
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L * eta * Lᵀ = eta) {c : ℝ} {k : Fin 4 → ℝ}
    (hk : k = c • (L *ᵥ ray)) :
    (c ^ 2 • tidal (frameChange L R)).trace = quad (contraction R) k := by
  rw [Matrix.trace_smul, screen_trace (frameChange_symmetries L h),
    contraction_frameChange L hL, quad_frame, hk, quad_smul, smul_eq_mul]

/-- A reflection of space in the plane perpendicular to `(x, y, z)`, with `d = x² + y² + z²`,
and time left alone. -/
noncomputable def reflect (x y z d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, 1 - 2 * x * x / d, -(2 * x * y / d), -(2 * x * z / d);
    0, -(2 * y * x / d), 1 - 2 * y * y / d, -(2 * y * z / d);
    0, -(2 * z * x / d), -(2 * z * y / d), 1 - 2 * z * z / d]

/-- The reflection is a Lorentz matrix. -/
theorem reflect_lorentz (x y z d : ℝ) (hd : d = x ^ 2 + y ^ 2 + z ^ 2) (hd0 : d ≠ 0) :
    reflect x y z d * eta * (reflect x y z d)ᵀ = eta := by
  subst hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect, eta, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- **Every light ray has an adapted frame.** For every light ray `k` there are a Lorentz
matrix `L` and a number `c` with `k = c L (1, 1, 0, 0)`. If `k` points along `x`, `L = 1`.
Otherwise `L` reflects the `x` axis onto the direction of `k`. The zero vector also counts as a
light ray in `Horizon`; it takes `c = 0`. -/
theorem adapted_frame (k : Fin 4 → ℝ) (hk : IsLightRay k) :
    ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ), L * eta * Lᵀ = eta ∧ k = c • (L *ᵥ ray) := by
  have hk4 : k = ![k 0, k 1, k 2, k 3] := by
    ext i
    fin_cases i <;> rfl
  have hn : k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    rw [hk4] at hk
    exact (lightRay_vec _ _ _ _).1 hk
  by_cases h1 : k 1 = k 0
  · have h23 : k 2 ^ 2 + k 3 ^ 2 = 0 := by rw [h1] at hn; linarith
    have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 2), sq_nonneg (k 3)]
    have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 2), sq_nonneg (k 3)]
    refine ⟨1, k 0, by simp, ?_⟩
    rw [Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [LightSheets.ray, h1, h2, h3]
  · have ht : k 0 ≠ 0 := by
      intro h0
      apply h1
      rw [h0] at hn ⊢
      nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have hx : k 0 - k 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have hd0 : 2 * k 0 * (k 0 - k 1) ≠ 0 := by positivity
    refine ⟨reflect (k 0 - k 1) (-k 2) (-k 3) (2 * k 0 * (k 0 - k 1)), k 0,
      reflect_lorentz _ _ _ _ (by linear_combination hn) hd0, ?_⟩
    ext i
    fin_cases i <;> simp [reflect, LightSheets.ray]
    · field_simp
      ring
    · field_simp
    · field_simp

/-- **A tidal matrix for every light ray.** Whatever the tensor `R`, a family `K` of matrices
with the property that `jacobson_from_screen` asks of the tidal matrices exists. This shows that
hypothesis can be met on its own. `jacobson_from_screen_assumptions_can_hold` meets it together
with all the other hypotheses of that theorem. -/
theorem screen_frames_exist (R : Tensor) :
    ∃ K : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ, ∀ k, IsLightRay k →
      ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ), L * eta * Lᵀ = eta ∧ k = c • (L *ᵥ ray) ∧
        K k = c ^ 2 • tidal (frameChange L R) := by
  classical
  refine ⟨fun k => if h : IsLightRay k then
      Classical.choose (Classical.choose_spec (adapted_frame k h)) ^ 2 •
        tidal (frameChange (Classical.choose (adapted_frame k h)) R) else 0,
    fun k hk => ?_⟩
  have spec := Classical.choose_spec (Classical.choose_spec (adapted_frame k hk))
  exact ⟨_, _, spec.1, spec.2, by simp only [dif_pos hk]⟩

/-- **The screen gives the tidal hypothesis of Jacobson's argument.** Fix a point of spacetime
with Riemann tensor `R`, written in an orthonormal frame, and energy and momentum `T` there.
`R` need only have the algebraic symmetries of a Riemann tensor (`RiemannSymmetries`). Its
Ricci contraction plays the part of `Ric` in `jacobson_geometric_half`.

That theorem took, for every light ray `k`, the trace of the tidal matrix of the bundle along
`k` to be `R(k, k)`. Here that hypothesis is replaced by what the tidal matrix is. For each
light ray there are a Lorentz matrix `L` and a number `c` with `k = c L (1, 1, 0, 0)`, and the
tidal matrix at the point is the one seen in that frame: the entries `R(eᵢ, k, eⱼ, k)` for the
two frame vectors `e₂, e₃` across the ray. `adapted_frame` shows that every light ray has such
a frame, and `jacobson_from_screen_assumptions_can_hold` that all the hypotheses below can hold
at once.

By `screen_trace`, used in the frame of each ray (`adapted_screen_trace`), the trace of that
matrix is `R(k, k)`. This supplies the tidal hypothesis of `jacobson_geometric_half`. The other
hypotheses are those of that theorem, unchanged: geodesic deviation for the bundle, a bundle
that can be inverted and is parallel at the point, the flux of energy along the ray, and the
heat law on every short stretch. The conclusion is Einstein's equation at the point, up to one
number `f`. -/
theorem jacobson_from_screen (R : Tensor) (hRs : RiemannSymmetries R)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : T.IsSymm)
    (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (hdev : ∀ k, IsLightRay k → ∀ᶠ s in nhds (0 : ℝ),
      Raychaudhuri.Deviation (J k) (J' k) (K k) s)
    (hdet : ∀ k, IsLightRay k → (J k 0).det ≠ 0)
    (hpar : ∀ k, IsLightRay k → Raychaudhuri.deformation (J k) (J' k) 0 = 0)
    (hK : ∀ k, IsLightRay k → ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ),
      L * eta * Lᵀ = eta ∧ k = c • (L *ᵥ ray) ∧ K k 0 = c ^ 2 • tidal (frameChange L R))
    (hflux : ∀ k, IsLightRay k → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → ∀ᶠ s in nhds (0 : ℝ), ContinuousAt (Tk k) s)
    (hclausius : ∀ k, IsLightRay k → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Raychaudhuri.heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
        * (1 / (4 * hbar * G) * Raychaudhuri.areaChange
          (Raychaudhuri.expansion (J k) (J' k)) ε)) :
    ∃ f : ℝ, contraction R + f • eta = (8 * Real.pi * G) • T := by
  refine Raychaudhuri.jacobson_geometric_half (contraction R) T (contraction_symm hRs) hT
    hbar G κ hh hG hκ J J' K Tk hdev hdet hpar ?_ hflux hTc hclausius
  intro k hk
  obtain ⟨L, c, hL, hkL, hKk⟩ := hK k hk
  rw [hKk]
  exact adapted_screen_trace hRs hL hkL

/-! ### Every hypothesis of `jacobson_from_screen` at once -/

section Witness

open scoped Matrix.Norms.Operator

/-- A bundle of light rays with a given tidal matrix `K₀` at the point: the separations are
`J(s) = exp(-s² K₀ / 2)`, a matrix exponential. -/
noncomputable def expJ (K0 : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp ((-(s ^ 2 / 2)) • K0)

/-- The rate of change of the bundle `expJ`, `J'(s) = -s J(s) K₀`. -/
noncomputable def expJ' (K0 : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-s) • (expJ K0 s * K0)

/-- The tidal matrix that the bundle `expJ` needs, `K(s) = K₀ - s² K₀²`. At `s = 0` it is
`K₀`. -/
noncomputable def expK (K0 : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  K0 - s ^ 2 • (K0 * K0)

/-- `K₀` commutes with its own exponential. -/
theorem expJ_comm (K0 : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : K0 * expJ K0 s = expJ K0 s * K0 :=
  ((Commute.refl K0).smul_right _).exp_right.eq

/-- The bundle `expJ` obeys geodesic deviation, `J'' = -K J`, at every `s`. -/
theorem expJ_deviation (K0 : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Raychaudhuri.Deviation (expJ K0) (expJ' K0) (expK K0) t := by
  have hp : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
    have h := ((hasDerivAt_pow 2 t).div_const 2).neg
    exact h.congr_deriv (by push_cast; ring)
  have hv : HasDerivAt (expJ K0) (expJ' K0 t) t := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) K0 (-(t ^ 2 / 2))).scomp t hp
    exact h
  refine ⟨hv, ?_⟩
  have h : HasDerivAt (fun y => (-y) • (expJ K0 y * K0))
      ((-t) • (expJ' K0 t * K0) + (-1 : ℝ) • (expJ K0 t * K0)) t :=
    (hasDerivAt_id' t).neg.smul (hv.mul_const K0)
  refine h.congr_deriv ?_
  have hc := expJ_comm K0 t
  have e1 : expJ' K0 t * K0 = (-t) • (K0 * K0 * expJ K0 t) := by
    rw [expJ', smul_mul_assoc, ← hc, mul_assoc, ← hc, ← mul_assoc]
  rw [e1, ← hc, expK, sub_mul, smul_mul_assoc]
  module

/-- At `s = 0` the bundle `expJ` is the identity. -/
theorem expJ_zero (K0 : Matrix (Fin 2) (Fin 2) ℝ) : expJ K0 0 = 1 := by
  simp [expJ, NormedSpace.exp_zero]

/-- The expansion of the bundle `expJ` is exactly `-tr(K₀) s`. -/
theorem expJ_expansion (K0 : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    Raychaudhuri.expansion (expJ K0) (expJ' K0) s = -K0.trace * s := by
  have hu : IsUnit (expJ K0 s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _)
  unfold Raychaudhuri.expansion Raychaudhuri.deformation expJ'
  rw [smul_mul_assoc, ← expJ_comm, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Every hypothesis of `jacobson_from_screen` can be met at once.** Let `R` have the
symmetries of a Riemann tensor, and suppose its Ricci contraction obeys `R + f g = 8 π G T`
at the point. Then there are bundles, tidal matrices and energy flows, one for each light ray,
that meet all the hypotheses of `jacobson_from_screen` together.

For a light ray `k`, `K₀` is the tidal matrix of `R` in a frame adapted to `k`
(`screen_frames_exist`). The bundle is `J(s) = exp(-s² K₀ / 2)`, which obeys geodesic
deviation with the tidal matrix `K(s) = K₀ - s² K₀²`, so `K(0) = K₀`. It is the identity at
`s = 0`, parallel there, and its expansion is exactly `-tr(K₀) s`. By `adapted_screen_trace`,
`tr K₀ = R(k, k)`, so this is the expansion of the model in `jacobson_assumptions_can_hold`.
The flow is the steady `T(k, k)`, and the heat law holds by `einstein_gives_clausius`.

So the hypotheses of `jacobson_from_screen` are not contradictory, and they hold whenever its
conclusion does. -/
theorem jacobson_from_screen_assumptions_can_hold (R : Tensor) (hRs : RiemannSymmetries R)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (f hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0)
    (hE : contraction R + f • eta = (8 * Real.pi * G) • T) :
    ∃ (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ k, IsLightRay k → ∀ᶠ s in nhds (0 : ℝ),
        Raychaudhuri.Deviation (J k) (J' k) (K k) s) ∧
      (∀ k, IsLightRay k → (J k 0).det ≠ 0) ∧
      (∀ k, IsLightRay k → Raychaudhuri.deformation (J k) (J' k) 0 = 0) ∧
      (∀ k, IsLightRay k → ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ),
        L * eta * Lᵀ = eta ∧ k = c • (L *ᵥ ray) ∧ K k 0 = c ^ 2 • tidal (frameChange L R)) ∧
      (∀ k, IsLightRay k → Tk k 0 = quad T k) ∧
      (∀ k, IsLightRay k → ∀ᶠ s in nhds (0 : ℝ), ContinuousAt (Tk k) s) ∧
      (∀ k, IsLightRay k → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Raychaudhuri.heat κ (Tk k) ε = hbar * κ / (2 * Real.pi)
          * (1 / (4 * hbar * G) * Raychaudhuri.areaChange
            (Raychaudhuri.expansion (J k) (J' k)) ε)) := by
  obtain ⟨K0, hK0⟩ := screen_frames_exist R
  have htr : ∀ k, IsLightRay k → (K0 k).trace = quad (contraction R) k := by
    intro k hk
    obtain ⟨L, c, hL, hkL, hKk⟩ := hK0 k hk
    rw [hKk]
    exact adapted_screen_trace hRs hL hkL
  refine ⟨fun k => expJ (K0 k), fun k => expJ' (K0 k), fun k => expK (K0 k),
    fun k _ => quad T k, fun k _ => Filter.Eventually.of_forall fun s => expJ_deviation _ s,
    fun k _ => by simp [expJ_zero], fun k _ => by simp [Raychaudhuri.deformation, expJ'],
    fun k hk => ?_, fun k _ => rfl,
    fun k _ => Filter.Eventually.of_forall fun s => continuousAt_const,
    fun k hk => Filter.Eventually.of_forall fun ε => ?_⟩
  · obtain ⟨L, c, hL, hkL, hKk⟩ := hK0 k hk
    exact ⟨L, c, hL, hkL, by simp [expK, hKk]⟩
  · have hfun : Raychaudhuri.expansion (expJ (K0 k)) (expJ' (K0 k))
        = fun s => -(quad (contraction R) k) * s := by
      funext s
      rw [expJ_expansion, htr k hk]
    show Raychaudhuri.heat κ (fun _ => quad T k) ε = hbar * κ / (2 * Real.pi)
      * (1 / (4 * hbar * G)
        * Raychaudhuri.areaChange (Raychaudhuri.expansion (expJ (K0 k)) (expJ' (K0 k))) ε)
    rw [hfun]
    exact Raychaudhuri.einstein_gives_clausius _ T f hbar G κ hh hG hE k hk ε

end Witness

end Screen

/-! ## Schwarzschild's black hole, then its temperature -/

section Temperature

/-- **The horizon of Schwarzschild's solution has Hawking's temperature.** Units have `c = 1`.
Take Schwarzschild's solution of mass `M` in ingoing coordinates, and a radius `r` where the
lapse `f = 1 - 2 G M / r` vanishes. Such an `r` is not zero, since the lapse is `1` there, and by
`lapse_eq_zero_iff` it is the horizon `r = 2 G M`. Let `κ` be the connection component
`Γ^v_{vv}` there. By `horizon_generator`, whose other components vanish, the generator `∂_v` of
the horizon is carried into itself, `∇_v ∂_v = κ ∂_v`, and `κ = G M / r²`. By
`surface_gravity` this rate is the surface gravity of `Unruh.lean`. Put in
`hawking_temperature`, the temperature whose period in imaginary time is `2 π / κ` is
`ħ / (8 π G M k_B)`. No extra input: the connection component is that of the solution, and
the angular entries `s`, `co`, `csc` play no part in it. -/
theorem hawking_temperature_from_horizon (G hbar kB M r s co csc : ℝ) (hG : 0 < G)
    (hk : 0 < kB) (hM : 0 < M) (hf : Schwarzschild.lapse (G * M) r⁻¹ = 0) :
    Unruh.kmsTemperature hbar kB
        (2 * Real.pi / Schwarzschild.ingoingConnection (G * M) r r⁻¹ s co csc 0 0 0)
      = hbar / (8 * Real.pi * G * M * kB) := by
  have hr : r ≠ 0 := by
    rintro rfl
    simp [Schwarzschild.lapse] at hf
  have hgen := Schwarzschild.horizon_generator (G * M) r r⁻¹ s co csc hf 0
  rw [if_pos rfl] at hgen
  have hrad := (Schwarzschild.lapse_eq_zero_iff G M r hr).1 hf
  have hm : G * M ≠ 0 := by positivity
  rw [hgen, hrad, show 2 * G * M = 2 * (G * M) by ring, Schwarzschild.surface_gravity hm]
  have h := Unruh.hawking_temperature G hbar 1 kB M hG one_pos hk hM
  simp only [mul_one, one_pow, div_one, Scales.temperature] at h
  rwa [show 2 * G * M = 2 * (G * M) by ring] at h

/-- **Unruh's formula at the rate of the horizon generator.** Units have `c = 1`. With `κ` the
rate at which the horizon generator of Schwarzschild's solution is carried into itself
(`horizon_generator` at the radius where the lapse vanishes, `lapse_eq_zero_iff`), Unruh's
temperature `ħ κ / (2 π k_B)` is the temperature `ħ / (8 π G M k_B)` of the black hole, by
`black_hole_temperature_is_horizon_temperature`. No extra input. -/
theorem horizon_rate_is_unruh_temperature (G hbar kB M r s co csc : ℝ) (hG : 0 < G)
    (hk : 0 < kB) (hM : 0 < M) (hf : Schwarzschild.lapse (G * M) r⁻¹ = 0) :
    hbar * Schwarzschild.ingoingConnection (G * M) r r⁻¹ s co csc 0 0 0 / (2 * Real.pi * kB)
      = hbar / (8 * Real.pi * G * M * kB) := by
  have hr : r ≠ 0 := by
    rintro rfl
    simp [Schwarzschild.lapse] at hf
  have hgen := Schwarzschild.horizon_generator (G * M) r r⁻¹ s co csc hf 0
  rw [if_pos rfl] at hgen
  have hrad := (Schwarzschild.lapse_eq_zero_iff G M r hr).1 hf
  have hκ : G * M * r⁻¹ ^ 2 = 1 / (4 * G * M) := by
    rw [hrad]
    field_simp
    ring
  have h := Horizon.black_hole_temperature_is_horizon_temperature G hbar 1 kB M hG one_pos hk hM
  simp only [one_pow, mul_one] at h
  rw [hgen, hκ, h]

end Temperature

/-! ## Schwarzschild's black hole, then the smallest length -/

section SmallestLength

/-- **The probe's horizon stays inside the region exactly above the smallest length.** A probe
that resolves a distance `Δx` carries the energy `ħ c / Δx`, so the mass `M = ħ / (c Δx)`.
Schwarzschild's lapse for that mass is `1 - 2 m / r` with `m = G M / c²`, the parameter `G M`
of `Schwarzschild.lean` (which has `c = 1`) with `c` put back. Every radius where it vanishes
lies within `Δx` exactly when `Δx ≥ √(2 G ħ / c³)`. The horizon radius comes from
`lapse_eq_zero_iff`, and the bound from `smallest_length`. -/
theorem probe_horizon_inside (G hbar c dx : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hx : 0 < dx) :
    (∀ r : ℝ, Schwarzschild.lapse (G / c ^ 2 * (hbar / (c * dx))) r⁻¹ = 0 → r ≤ dx)
      ↔ Real.sqrt (2 * (G * hbar / c ^ 3)) ≤ dx := by
  have hrs : 2 * (G / c ^ 2) * (hbar / (c * dx)) = 2 * G / c ^ 4 * (hbar * c / dx) := by
    field_simp
  have hpos : 0 < 2 * (G / c ^ 2) * (hbar / (c * dx)) := by positivity
  rw [← Edge.smallest_length G hbar c dx hG hh hc hx, ← hrs]
  constructor
  · intro h
    exact h _ ((Schwarzschild.lapse_eq_zero_iff _ _ _ hpos.ne').2 rfl)
  · intro h r hf
    have hr : r ≠ 0 := by
      rintro rfl
      simp [Schwarzschild.lapse] at hf
    rw [(Schwarzschild.lapse_eq_zero_iff _ _ r hr).1 hf]
    exact h

/-- **The same bound with areas.** For the probe of `probe_horizon_inside`, the area of its
horizon, `Scales.area G c M` with `M = ħ / (c Δx)`, is that of the sphere at the horizon
radius computed from the metric (`horizon_area`, with `G M / c²` in place of the `G M` of
`Schwarzschild.lean`). It is at most the area of the sphere of radius `Δx` exactly when
`Δx ≥ √(2 G ħ / c³)`, by `sphere_area` and `smallest_length`. -/
theorem probe_horizon_area_inside (G hbar c dx : ℝ) (hG : 0 < G) (hh : 0 < hbar)
    (hc : 0 < c) (hx : 0 < dx) :
    Scales.area G c (hbar / (c * dx)) ≤ Schwarzschild.sphereArea dx
      ↔ Real.sqrt (2 * (G * hbar / c ^ 3)) ≤ dx := by
  have hrs : 2 * (G / c ^ 2) * (hbar / (c * dx)) = 2 * G / c ^ 4 * (hbar * c / dx) := by
    field_simp
  have hpos : 0 < 2 * (G / c ^ 2) * (hbar / (c * dx)) := by positivity
  have harea : Scales.area G c (hbar / (c * dx))
      = Schwarzschild.sphereArea (2 * (G / c ^ 2) * (hbar / (c * dx))) := by
    rw [Schwarzschild.horizon_area]
    unfold Scales.area
    field_simp
  rw [harea, Schwarzschild.sphere_area, Schwarzschild.sphere_area,
    ← Edge.smallest_length G hbar c dx hG hh hc hx, ← hrs,
    mul_le_mul_iff_of_pos_left (by positivity), sq_le_sq₀ hpos.le hx.le]

end SmallestLength

end FromAxioms.GravityLinks
