import math.AntiDeSitter

/-!
# A Klein-Gordon field on anti-de Sitter space

We contract the scalar Hessian with the inverse Poincaré metric, using the actual
Levi-Civita connection. The coefficient of a radial power is Δ(Δ - d). A real
power exists precisely at or above the Breitenlohner-Freedman bound.

Here μ is the signed squared mass times L². It can be negative. The boundary
calculation also treats a power times a regular profile with tangential derivatives.
The regularity of such a profile is a hypothesis about the solution.

See McGreevy, arXiv:0909.0518, section 4.
-/

namespace Theory.AdSScalar

open Matrix Filter Topology Set
open Theory.Curvature Theory.AntiDeSitter

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n d : ℕ}

/-- The wave operator on scalars, by contraction of the covariant Hessian. -/
def wave (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
    (gi : Matrix (Fin n) (Fin n) A) (φ : A) : A :=
  ∑ i, ∑ j, gi i j * (δ i (δ j φ) - ∑ k, Γ i k j * δ k φ)

/-- Tangential wave operator with negative time direction. -/
def boundaryWave (δ : Fin (d + 1) → Derivation ℝ A A) (φ : A) : A :=
  ∑ i : Fin d, (if i.val = 0 then (-1 : A) else 1) * δ i.succ (δ i.succ φ)

/-- First contract with the inverse metric for radius one. -/
theorem wave_unit (δ : Fin (d + 1) → Derivation ℝ A A) (φ : A) {w v : A}
    (hi : w * v = 1) :
    wave δ (connection (minkowski d w)) (radial (minkowski d v)) φ =
      δ 0 (δ 0 φ) + d • δ 0 φ + v * boundaryWave δ φ := by
  have hd : (d : A) * δ 0 φ = ∑ _ : Fin d, δ 0 φ := by simp
  simp [wave, connection, radial, minkowski, Matrix.diagonal_apply, Fin.sum_univ_succ,
    ite_mul, boundaryWave, Finset.mul_sum, add_assoc]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> linear_combination δ 0 φ * hi

/-- The scale L drops out after multiplication by L². -/
theorem wave_scale (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
    (gi : Matrix (Fin n) (Fin n) A) (φ : A) {L : ℝ} (hL : L ≠ 0) :
    L ^ 2 • wave δ Γ ((1 / L ^ 2) • gi) φ = wave δ Γ gi φ := by
  simp only [wave, Matrix.smul_apply, smul_mul_assoc, ← Finset.smul_sum, smul_smul,
    show L ^ 2 * (1 / L ^ 2) = (1 : ℝ) by field_simp, one_smul]

noncomputable def adsWave (L : ℝ) (φ : SmoothFn (d + 1)) : SmoothFn (d + 1) :=
  wave (smoothD (d + 1)) (leviCivita (smoothD (d + 1)) (ads d L) (adsInv d L)) (adsInv d L) φ

/-- In log coordinates the tangential wave operator is suppressed by exp(-2r) = z². -/
theorem ads_wave {L : ℝ} (hL : L ≠ 0) (φ : SmoothFn (d + 1)) :
    L ^ 2 • adsWave L φ =
      smoothD (d + 1) 0 (smoothD (d + 1) 0 φ) + d • smoothD (d + 1) 0 φ +
        expCoord 0 (-2) * boundaryWave (smoothD (d + 1)) φ := by
  unfold adsWave ads adsInv
  rw [metric_connection _ _ _ (smooth_warp d) (minkowski_inverse (expCoord_inverse 0 2)) hL,
    inverseMetric, wave_scale _ _ _ _ hL, wave_unit _ _ (expCoord_inverse 0 2)]

/-- z^Δ as a smooth function of the log coordinate. -/
noncomputable def mode (d : ℕ) (Δ : ℝ) : SmoothFn (d + 1) :=
  expCoord 0 (-Δ)

theorem mode_value (x : Fin (d + 1) → ℝ) (Δ : ℝ) :
    (mode d Δ : (Fin (d + 1) → ℝ) → ℝ) x = Real.exp (-x 0) ^ Δ := by
  change Real.exp (-Δ * x 0) = _
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

theorem mode_nonzero (d : ℕ) (Δ : ℝ) : mode d Δ ≠ 0 := by
  intro h
  have he := congrArg (fun f : SmoothFn (d + 1) => (f : (Fin (d + 1) → ℝ) → ℝ) 0) h
  exact (Real.exp_ne_zero _) he

theorem mode_wave {L : ℝ} (hL : L ≠ 0) (d : ℕ) (Δ : ℝ) :
    L ^ 2 • adsWave L (mode d Δ) = (Δ * (Δ - d)) • mode d Δ := by
  rw [ads_wave hL]
  have hz : boundaryWave (smoothD (d + 1)) (mode d Δ) = 0 := by
    simp [boundaryWave, mode, expCoord_deriv, Ne.symm (Fin.succ_ne_zero _)]
  rw [hz, mul_zero, add_zero, mode, expCoord_deriv, ite_eq_left rfl, Derivation.map_smul,
    expCoord_deriv, ite_eq_left rfl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    ← add_smul]
  congr 1
  ring

/-- Exact mass-dimension relation. The signed squared mass is m2. -/
theorem mass_dimension {L : ℝ} (hL : L ≠ 0) (d : ℕ) (Δ m2 : ℝ) :
    adsWave L (mode d Δ) = m2 • mode d Δ ↔ Δ * (Δ - d) = m2 * L ^ 2 := by
  have hg := mode_wave hL d Δ
  constructor
  · intro h
    rw [h, smul_smul, mul_comm] at hg
    exact smul_left_injective ℝ (mode_nonzero d Δ) hg.symm
  · intro h
    apply smul_right_injective _ (pow_ne_zero 2 hL)
    dsimp only
    rw [hg, h, smul_smul, mul_comm]

/-! ## The Breitenlohner-Freedman threshold -/

noncomputable def lower (d μ : ℝ) : ℝ := d / 2 - Real.sqrt (d ^ 2 / 4 + μ)
noncomputable def upper (d μ : ℝ) : ℝ := d / 2 + Real.sqrt (d ^ 2 / 4 + μ)

theorem dimension_roots (d μ Δ : ℝ) (h : -(d ^ 2) / 4 ≤ μ) :
    Δ * (Δ - d) = μ ↔ Δ = lower d μ ∨ Δ = upper d μ := by
  have hr : (Δ - lower d μ) * (Δ - upper d μ) = Δ * (Δ - d) - μ := by
    unfold lower upper
    linear_combination -Real.sq_sqrt (show 0 ≤ d ^ 2 / 4 + μ by linarith)
  rw [← sub_eq_zero, ← hr, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem breitenlohner_freedman (d μ : ℝ) :
    (∃ Δ : ℝ, Δ * (Δ - d) = μ) ↔ -(d ^ 2) / 4 ≤ μ := by
  constructor
  · rintro ⟨Δ, rfl⟩
    nlinarith [sq_nonneg (Δ - d / 2)]
  · intro h
    exact ⟨upper d μ, (dimension_roots d μ _ h).mpr (.inr rfl)⟩

theorem real_mode_iff {L : ℝ} (hL : L ≠ 0) (d : ℕ) (m2 : ℝ) :
    (∃ Δ : ℝ, adsWave L (mode d Δ) = m2 • mode d Δ) ↔
      -((d : ℝ) ^ 2) / 4 ≤ m2 * L ^ 2 := by
  simp_rw [mass_dimension hL, breitenlohner_freedman]

/-! ## Regular leading terms at the boundary -/

section Boundary

local notation "D" => smoothD (d + 1)

theorem mode_radial (Δ : ℝ) :
    D 0 (mode d Δ) = -Δ • mode d Δ := by
  rw [mode, expCoord_deriv, ite_eq_left rfl]

theorem mode_tangential (Δ : ℝ) (i : Fin d) :
    D i.succ (mode d Δ) = 0 := by
  rw [mode, expCoord_deriv, ite_eq_right (Fin.succ_ne_zero i).symm]

theorem boundary_product (Δ : ℝ) (f : SmoothFn (d + 1)) :
    boundaryWave D (mode d Δ * f) = mode d Δ * boundaryWave D f := by
  simp only [boundaryWave, Derivation.leibniz, smul_eq_mul, mode_tangential,
    mul_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Factor out z^Δ from the exact field equation. In particular the coefficient of
the undifferentiated profile is fixed by the curvature calculation. -/
theorem profile_equation {L : ℝ} (hL : L ≠ 0) (Δ m2 : ℝ) (f : SmoothFn (d + 1)) :
    adsWave L (mode d Δ * f) = m2 • (mode d Δ * f) ↔
      D 0 (D 0 f) + ((d : ℝ) - 2 * Δ) • D 0 f + expCoord 0 (-2) * boundaryWave D f +
        (Δ * (Δ - d) - m2 * L ^ 2) • f = 0 := by
  have hunit : IsUnit (mode d Δ) :=
    IsUnit.of_mul_eq_one _ (expCoord_inverse 0 (-Δ))
  rw [← (smul_right_injective (SmoothFn (d + 1)) (pow_ne_zero 2 hL)).eq_iff]
  rw [ads_wave hL, ← sub_eq_zero]
  conv_rhs => rw [← hunit.mul_right_eq_zero]
  apply iff_of_eq
  congr 1
  rw [boundary_product, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [Derivation.leibniz, smul_eq_mul, mode_radial, map_add,
    Algebra.smul_def, map_sub, map_mul, map_neg, map_natCast, map_ofNat, map_pow,
    Derivation.map_algebraMap]
  ring

/-- Approach the boundary at fixed tangential coordinates y. -/
noncomputable def point (y : Fin d → ℝ) (z : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (-Real.log z) y

noncomputable def along (y : Fin d → ℝ) (f : SmoothFn (d + 1)) (z : ℝ) : ℝ :=
  (f : (Fin (d + 1) → ℝ) → ℝ) (point y z)

theorem along_mode (y : Fin d → ℝ) (Δ : ℝ) {z : ℝ} (hz : 0 < z) :
    along y (mode d Δ) z = z ^ Δ := by
  rw [along, mode_value]
  simp [point, Real.exp_log hz]

theorem leading_asymptotic (y : Fin d → ℝ) (Δ a : ℝ) (f : SmoothFn (d + 1))
    (ha : Tendsto (along y f) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun z => along y (mode d Δ * f) z / z ^ Δ) (𝓝[>] 0) (𝓝 a) := by
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change along y f z = along y (mode d Δ) z * along y f z / z ^ Δ
  rw [along_mode y Δ hz]
  exact (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hz Δ).ne').symm

/-- Any nonzero regular leading coefficient must have an indicial root as exponent.
Tangential derivatives can be nonzero. Boundedness here is expressed by a finite limit. -/
theorem boundary_dimension {L : ℝ} (hL : L ≠ 0) (Δ m2 : ℝ) (f : SmoothFn (d + 1))
    (hkg : adsWave L (mode d Δ * f) = m2 • (mode d Δ * f)) (y : Fin d → ℝ)
    (a b : ℝ) (hne : a ≠ 0) (ha : Tendsto (along y f) (𝓝[>] 0) (𝓝 a))
    (h₁ : Tendsto (along y (D 0 f)) (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (along y (D 0 (D 0 f))) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (along y (boundaryWave D f)) (𝓝[>] 0) (𝓝 b)) :
    Δ * (Δ - d) = m2 * L ^ 2 := by
  have he := (profile_equation hL Δ m2 f).mp hkg
  have hz : Tendsto (along y (expCoord 0 (-2))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun z : ℝ => z ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0))).pow 2
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z h
    simpa [mode] using (along_mode y 2 (show 0 < z from h)).symm
  have ht := ((h₂.add (h₁.const_mul ((d : ℝ) - 2 * Δ))).add (hz.mul hb)).add
    (ha.const_mul (Δ * (Δ - d) - m2 * L ^ 2))
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0)
      (𝓝 (0 + ((d : ℝ) - 2 * Δ) * 0 + 0 * b + (Δ * (Δ - d) - m2 * L ^ 2) * a)) := by
    refine ht.congr fun z => ?_
    exact congrArg (fun g => along y g z) he
  have h := tendsto_nhds_unique hzero tendsto_const_nhds
  simpa [hne, sub_eq_zero] using h

end Boundary

/-! ## All smooth, tangentially constant solutions at and above threshold -/

section RadialModes

local notation "D" => smoothD (d + 1)

/-- No dependence on time or the other boundary coordinates. -/
def Radial (f : SmoothFn (d + 1)) : Prop := ∀ i : Fin d, D i.succ f = 0

noncomputable def shift (a : ℝ) (f : SmoothFn (d + 1)) := D 0 f + a • f

theorem Radial.shifted {f : SmoothFn (d + 1)} (hf : Radial f) (a : ℝ) :
    Radial (shift a f) := by
  intro i
  rw [shift, map_add, smoothD_commuting _ i.succ 0, Derivation.map_smul, hf i]
  simp

theorem shift_mode (a b : ℝ) :
    shift b (mode d a) = (b - a) • mode d a := by
  rw [shift, mode_radial, ← add_smul, sub_eq_neg_add]

theorem shift_smul (a c : ℝ) (f : SmoothFn (d + 1)) :
    shift a (c • f) = c • shift a f := by
  rw [shift, shift, Derivation.map_smul, smul_add, smul_comm a c]

theorem shift_sub (a : ℝ) (f g : SmoothFn (d + 1)) :
    shift a (f - g) = shift a f - shift a g := by
  simp only [shift, map_sub, smul_sub]
  abel

/-- Integrating factor exp(ar). All partial derivatives of the product vanish. -/
theorem shift_kernel {f : SmoothFn (d + 1)} (hf : Radial f) (a : ℝ) :
    shift a f = 0 ↔ ∃ c : ℝ, f = c • mode d a := by
  constructor
  · intro he
    have hd : ∀ i, D i (expCoord 0 a * f) = 0 := by
      intro i
      rw [Derivation.leibniz, expCoord_deriv]
      cases i using Fin.cases with
      | zero =>
        rw [ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_comm f,
          ← mul_smul_comm, ← mul_add, ← shift, he, mul_zero]
      | succ j => simp [Fin.succ_ne_zero j |>.symm, hf j]
    obtain ⟨c, hc⟩ := smooth_constant _ hd
    refine ⟨c, ?_⟩
    rw [mode, Algebra.smul_def, ← hc, mul_right_comm, expCoord_inverse, one_mul]
  · rintro ⟨c, rfl⟩
    rw [shift_smul, shift_mode, sub_self, zero_smul, smul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The Klein-Gordon equation factors into two commuting first order equations. -/
theorem factorization {f : SmoothFn (d + 1)} (hf : Radial f) {L : ℝ} (hL : L ≠ 0)
    (a b m2 : ℝ) (hs : a + b = d) (hm : -(a * b) = m2 * L ^ 2) :
    adsWave L f = m2 • f ↔ shift a (shift b f) = 0 := by
  have hz : boundaryWave D f = 0 := by
    unfold boundaryWave
    exact Finset.sum_eq_zero fun i _ => by rw [hf i, map_zero, mul_zero]
  rw [← (smul_right_injective (SmoothFn (d + 1)) (pow_ne_zero 2 hL)).eq_iff,
    ads_wave hL, hz, mul_zero, add_zero, smul_smul, mul_comm _ m2, ← hm, ← sub_eq_zero,
    ← Nat.cast_smul_eq_nsmul ℝ, ← hs]
  apply iff_of_eq
  congr 1
  simp only [shift, map_add, Derivation.map_smul, smul_add, smul_smul, add_smul, neg_smul]
  abel

/-- Normalized so that applying the b factor gives the a mode, even at a double root. -/
noncomputable def second (d : ℕ) (a b : ℝ) : SmoothFn (d + 1) :=
  if a = b then coord 0 * mode d a else (b - a)⁻¹ • mode d a

theorem second_radial (d : ℕ) (a b : ℝ) : Radial (second d a b) := by
  intro i
  unfold second
  split <;> simp [Derivation.leibniz, Derivation.map_smul, mode_tangential, coord_deriv,
    (Fin.succ_ne_zero i).symm]

theorem shift_second (d : ℕ) (a b : ℝ) : shift b (second d a b) = mode d a := by
  unfold second
  split
  · subst b
    rw [shift, Derivation.leibniz, mode_radial, coord_deriv, ite_eq_left rfl]
    simp only [smul_eq_mul, Algebra.smul_def, map_neg]
    ring
  · rename_i h
    rw [shift_smul, shift_mode, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm h))]

/-- Every smooth radial solution is a linear combination of these two modes. -/
theorem radial_classification {f : SmoothFn (d + 1)} (hf : Radial f) {L : ℝ} (hL : L ≠ 0)
    (a b m2 : ℝ) (hs : a + b = d) (hm : -(a * b) = m2 * L ^ 2) :
    adsWave L f = m2 • f ↔ ∃ c k : ℝ, f = c • mode d b + k • second d a b := by
  rw [factorization hf hL a b m2 hs hm, shift_kernel (hf.shifted b)]
  constructor
  · rintro ⟨k, hk⟩
    have hr : Radial (f - k • second d a b) := by
      intro i
      rw [map_sub, hf i, Derivation.map_smul, second_radial d a b i, smul_zero, sub_zero]
    have hz : shift b (f - k • second d a b) = 0 := by
      rw [shift_sub, shift_smul, shift_second, hk, sub_self]
    obtain ⟨c, hc⟩ := (shift_kernel hr b).mp hz
    exact ⟨c, k, sub_eq_iff_eq_add.mp hc⟩
  · rintro ⟨c, k, rfl⟩
    refine ⟨k, ?_⟩
    have ha : ∀ x y : SmoothFn (d + 1), shift b (x + y) = shift b x + shift b y := by
      intro x y
      simp only [shift, map_add, smul_add]
      abel
    rw [ha, shift_smul, shift_smul, shift_second, shift_mode, sub_self, zero_smul,
      smul_zero, zero_add]

/-- At the threshold the additional solution is -log(z) z^(d/2). -/
theorem threshold_log (y : Fin d → ℝ) {z : ℝ} (hz : 0 < z) :
    along y (second d (d / 2) (d / 2)) z =
      -Real.log z * z ^ ((d : ℝ) / 2) := by
  rw [second, ite_eq_left rfl, ← along_mode y _ hz]
  rfl

end RadialModes

end Theory.AdSScalar
