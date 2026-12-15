import FromAxioms.Raychaudhuri
import FromAxioms.Scales

/-!
# Area, entropy and an interval in anti-de Sitter space

* A local entropy gradient bound and an initial bound propagate by focusing. Integrating
  the true area rate gives the area difference, with no linear approximation. For a Jacobi
  matrix the symmetry needed for focusing propagates from the initial cut. The model
  from `Raychaudhuri` gives an example with positive entropy flow.
* We compare the Bekenstein and quarter-area expressions in physical units. The light
  sheet argument itself uses units with the speed of light and Boltzmann's constant one.
* On a static slice with line element L sqrt(dx² + dz²)/z, a function whose rate of
  change is bounded by the speed proves a global minimum among the admissible curves.
  The regulated endpoints lie on the semicircle at height ε. Their horizontal
  separation is smaller than the boundary width ℓ.
* Interpreting length divided by 4G as entropy is the Ryu-Takayanagi prescription.
  We compute its exact value and its logarithmic asymptote. The central charge and
  the Cardy expression enter as inputs to the comparisons.
* Two disjoint intervals have two noncrossing pairings. The shorter one switches
  with the product of the lengths. `mutualInfo` defines S(A) + S(B) - S(AB), and
  `mutualInfo_eq` shows it is the positive part of that gap. It is positive exactly
  when the cross ratio exceeds one half. Three intervals have five noncrossing
  pairings, and those entropies are monogamous. The same facts hold for the
  regulated arc length, with each width replaced by `regFactor`.
* For several intervals the entropy of the union is the least total length over the
  noncrossing pairings of the endpoints by semicircles. This restriction is an input.
  `crossing_pairing_longer` shows that for two intervals the crossing pairing is never
  shorter. Curves that do not pair the endpoints by semicircles are not compared.

The arguments follow Bousso, Flanagan and Marolf (hep-th/0305149) and
Ryu and Takayanagi (hep-th/0603001). No equivalence of quantum theories is assumed here.
-/

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real Matrix
open FromAxioms.Raychaudhuri

/-! ## The covariant entropy bound -/

/-- Focusing and the gradient bound propagate the initial entropy bound. -/
theorem entropy_flux_le (θ θ' s s' ρ : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2)
    (hθc : ContinuousOn θ (Icc 0 L)) (hθd : ∀ x ∈ Ioo 0 L, HasDerivAt θ (θ' x) x)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hfocus : ∀ x ∈ Ioo 0 L, θ' x ≤ -(θ x) ^ 2 / 2 - ρ x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ ρ x / (4 * l2))
    (h0 : s 0 ≤ -θ 0 / (4 * l2)) :
    ∀ x ∈ Icc 0 L, s x ≤ -θ x / (4 * l2) := by
  intro x hx
  have hanti : AntitoneOn (fun y => s y + θ y / (4 * l2)) (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (hsc.add (hθc.div_const _)) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun y => s y + θ y / (4 * l2)) (s' y + θ' y / (4 * l2)) y :=
        (hsd y hy).fun_add ((hθd y hy).div_const _)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun y => s y + θ y / (4 * l2)) (s' y + θ' y / (4 * l2)) y :=
        (hsd y hy).fun_add ((hθd y hy).div_const _)
      rw [hd.deriv]
      have h1 := hfocus y hy
      have h2 := hgrad y hy
      have h3 : θ' y / (4 * l2) ≤ (-(θ y) ^ 2 / 2 - ρ y) / (4 * l2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h4 : (-(θ y) ^ 2 / 2 - ρ y) / (4 * l2)
          = -((θ y) ^ 2 / (8 * l2)) - ρ y / (4 * l2) := by
        field_simp
        ring
      have h5 : 0 ≤ (θ y) ^ 2 / (8 * l2) := by positivity
      linarith
  have hx0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_refl 0, hx.1.trans hx.2⟩
  have h6 : s x + θ x / (4 * l2) ≤ s 0 + θ 0 / (4 * l2) := hanti hx0 hx hx.1
  have h7 : -θ 0 / (4 * l2) = -(θ 0 / (4 * l2)) := neg_div _ _
  have h8 : -θ x / (4 * l2) = -(θ x / (4 * l2)) := neg_div _ _
  linarith

/-- Integrate the flux along one generator, weighted by its changing area. -/
theorem covariant_entropy_bound (θ θ' s s' ρ area : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2)
    (hL : 0 ≤ L)
    (hθc : ContinuousOn θ (Icc 0 L)) (hθd : ∀ x ∈ Ioo 0 L, HasDerivAt θ (θ' x) x)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hAc : ContinuousOn area (Icc 0 L))
    (hAd : ∀ x ∈ Ioo 0 L, HasDerivAt area (θ x * area x) x)
    (hApos : ∀ x ∈ Icc 0 L, 0 ≤ area x)
    (hfocus : ∀ x ∈ Ioo 0 L, θ' x ≤ -(θ x) ^ 2 / 2 - ρ x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ ρ x / (4 * l2))
    (h0 : s 0 ≤ -θ 0 / (4 * l2)) :
    ∫ x in 0..L, s x * area x ≤ (area 0 - area L) / (4 * l2) := by
  have hflux := entropy_flux_le θ θ' s s' ρ l2 L hl hθc hθd hsc hsd hfocus hgrad h0
  have hint1 : IntervalIntegrable (fun x => s x * area x) volume 0 L :=
    (hsc.mul hAc).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable (fun x => θ x * area x) volume 0 L :=
    (hθc.mul hAc).intervalIntegrable_of_Icc hL
  have hFTC : ∫ x in 0..L, θ x * area x = area L - area 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hAc hAd hint2
  have hmono : ∫ x in 0..L, s x * area x
      ≤ ∫ x in 0..L, -(1 / (4 * l2)) * (θ x * area x) := by
    refine intervalIntegral.integral_mono_on hL hint1 (hint2.const_mul _) ?_
    intro x hx
    calc s x * area x ≤ -θ x / (4 * l2) * area x :=
          mul_le_mul_of_nonneg_right (hflux x hx) (hApos x hx)
      _ = -(1 / (4 * l2)) * (θ x * area x) := by ring
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  calc ∫ x in 0..L, s x * area x ≤ -(1 / (4 * l2)) * (area L - area 0) := hmono
    _ = (area 0 - area L) / (4 * l2) := by ring

/-- The twist of a symmetric deformation matrix vanishes. -/
theorem twist_eq_zero_of_symm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsSymm) :
    twist B = 0 := by
  unfold twist
  rw [hB.eq, sub_self, smul_zero]

/-- The focusing inequality. -/
theorem focusing_inequality (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) (hsym : (deformation J J' t).IsSymm) :
    ∃ θ' : ℝ, HasDerivAt (expansion J J') θ' t ∧
      θ' ≤ -(expansion J J' t) ^ 2 / 2 - (K t).trace := by
  refine ⟨_, raychaudhuri_two J J' K t h hdet, ?_⟩
  rw [twist_eq_zero_of_symm _ hsym]
  have h1 := trace_sq_symm_nonneg (shear (deformation J J' t)) (shear_isSymm _)
  simp only [Matrix.mul_zero, Matrix.trace_zero, sub_zero]
  have h2 : -(expansion J J' t ^ 2 / 2) = -(expansion J J' t) ^ 2 / 2 := by ring
  linarith

/-- The generalized covariant entropy bound before a caustic, for a twist-free bundle. -/
theorem covariant_entropy_bound_for_bundle (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (s s' : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2) (hL : 0 ≤ L)
    (hdev : ∀ x ∈ Icc 0 L, Deviation J J' K x)
    (hdet : ∀ x ∈ Icc 0 L, 0 < (J x).det)
    (hsym : ∀ x ∈ Icc 0 L, (deformation J J' x).IsSymm)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ (K x).trace / (4 * l2))
    (h0 : s 0 ≤ -expansion J J' 0 / (4 * l2)) :
    ∫ x in 0..L, s x * (J x).det ≤ ((J 0).det - (J L).det) / (4 * l2) := by
  have hR : ∀ x ∈ Icc 0 L, HasDerivAt (expansion J J')
      (-(expansion J J' x ^ 2 / 2)
        - (shear (deformation J J' x) * shear (deformation J J' x)).trace
        - (twist (deformation J J' x) * twist (deformation J J' x)).trace - (K x).trace) x :=
    fun x hx => raychaudhuri_two J J' K x (hdev x hx) (hdet x hx).ne'
  have hA : ∀ x ∈ Icc 0 L,
      HasDerivAt (fun y => (J y).det) (expansion J J' x * (J x).det) x :=
    fun x hx => area_rate J J' x (hdev x hx).velocity (hdet x hx).ne'
  refine covariant_entropy_bound (expansion J J') _ s s' (fun x => (K x).trace)
    (fun x => (J x).det) l2 L hl hL
    (fun x hx => (hR x hx).continuousAt.continuousWithinAt)
    (fun x hx => hR x (Ioo_subset_Icc_self hx)) hsc hsd
    (fun x hx => (hA x hx).continuousAt.continuousWithinAt)
    (fun x hx => hA x (Ioo_subset_Icc_self hx))
    (fun x hx => (hdet x hx).le) ?_ hgrad h0
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  rw [twist_eq_zero_of_symm _ (hsym x hx')]
  have h1 := trace_sq_symm_nonneg (shear (deformation J J' x)) (shear_isSymm _)
  simp only [Matrix.mul_zero, Matrix.trace_zero, sub_zero]
  have h2 : -(expansion J J' x ^ 2 / 2) = -(expansion J J' x) ^ 2 / 2 := by ring
  linarith

variable {m : ℕ}

/-- The transpose passes through the derivative. -/
theorem hasDerivAt_transpose {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {M' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (h : HasDerivAt M M' t) : HasDerivAt (fun s => (M s)ᵀ) M'ᵀ t :=
  (hasDerivAt_matrix_iff _ _ _).mpr fun i j => (hasDerivAt_matrix_iff _ _ _).mp h j i

/-- The derivative of a difference of matrices. -/
theorem hasDerivAt_sub {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {A' B' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s - B s) (A' - B') t :=
  (hasDerivAt_matrix_iff _ _ _).mpr fun i j =>
    ((hasDerivAt_matrix_iff _ _ _).mp hA i j).sub ((hasDerivAt_matrix_iff _ _ _).mp hB i j)

/-- The quantity `Jᵀ J' - J'ᵀ J` does not change along the ray when the tidal matrix is
symmetric. -/
theorem wronskian_hasDerivAt (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hK : (K t).IsSymm) :
    HasDerivAt (fun s => (J s)ᵀ * J' s - (J' s)ᵀ * J s) 0 t := by
  have h1 := hasDerivAt_mul (hasDerivAt_transpose h.velocity) h.law
  have h2 := hasDerivAt_mul (hasDerivAt_transpose h.law) h.velocity
  have h3 := hasDerivAt_sub h1 h2
  have e : (J' t)ᵀ * J' t + (J t)ᵀ * -(K t * J t) - ((-(K t * J t))ᵀ * J t + (J' t)ᵀ * J' t)
      = 0 := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, hK.eq]
    noncomm_ring
  rw [e] at h3
  exact h3

/-- A bundle has no twist exactly when `Jᵀ J' = J'ᵀ J`. -/
theorem deformation_isSymm_iff (J J' : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (hdet : (J t).det ≠ 0) :
    (deformation J J' t).IsSymm ↔ (J t)ᵀ * J' t - (J' t)ᵀ * J t = 0 := by
  have hunit : IsUnit (J t).det := IsUnit.mk0 _ hdet
  have hr : J t * (J t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hl : (J t)⁻¹ * J t = 1 := Matrix.nonsing_inv_mul _ hunit
  have hrT : ((J t)⁻¹)ᵀ * (J t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hr, Matrix.transpose_one]
  have hlT : (J t)ᵀ * ((J t)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
  unfold Matrix.IsSymm deformation
  rw [Matrix.transpose_mul, sub_eq_zero]
  constructor
  · intro h
    calc (J t)ᵀ * J' t = (J t)ᵀ * (J' t * (J t)⁻¹) * J t := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hl, Matrix.mul_one]
      _ = (J t)ᵀ * (((J t)⁻¹)ᵀ * (J' t)ᵀ) * J t := by rw [h]
      _ = (J' t)ᵀ * J t := by
          rw [← Matrix.mul_assoc, hlT, Matrix.one_mul]
  · intro h
    calc ((J t)⁻¹)ᵀ * (J' t)ᵀ = ((J t)⁻¹)ᵀ * ((J' t)ᵀ * J t) * (J t)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
      _ = ((J t)⁻¹)ᵀ * ((J t)ᵀ * J' t) * (J t)⁻¹ := by rw [h]
      _ = J' t * (J t)⁻¹ := by
          rw [← Matrix.mul_assoc, hrT, Matrix.one_mul]

/-- No twist at the start means no twist later. -/
theorem twist_free_stays_twist_free (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (L : ℝ)
    (hdev : ∀ x ∈ Icc 0 L, Deviation J J' K x)
    (hdet : ∀ x ∈ Icc 0 L, (J x).det ≠ 0)
    (hK : ∀ x ∈ Icc 0 L, (K x).IsSymm)
    (h0 : (deformation J J' 0).IsSymm) :
    ∀ x ∈ Icc 0 L, (deformation J J' x).IsSymm := by
  intro x hx
  have hx0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_refl 0, hx.1.trans hx.2⟩
  have hW : ∀ y ∈ Icc 0 L, HasDerivAt (fun s => (J s)ᵀ * J' s - (J' s)ᵀ * J s) 0 y :=
    fun y hy => wronskian_hasDerivAt J J' K y (hdev y hy) (hK y hy)
  rw [deformation_isSymm_iff J J' x (hdet x hx)]
  have hW0 := (deformation_isSymm_iff J J' 0 (hdet 0 hx0)).mp h0
  ext i j
  have hentry : ∀ y ∈ Icc 0 L,
      HasDerivAt (fun s => ((J s)ᵀ * J' s - (J' s)ᵀ * J s) i j) 0 y := by
    intro y hy
    have := (hasDerivAt_matrix_iff _ _ _).mp (hW y hy) i j
    simpa using this
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => ((J s)ᵀ * J' s - (J' s)ᵀ * J s) i j) (a := 0) (b := L)
    (fun y hy => (hentry y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hentry y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx
  rw [hconst]
  exact congrFun (congrFun hW0 i) j

/-! ## An example -/

theorem model_deformation (ρ s : ℝ) :
    deformation (modelJ ρ) (modelJ' ρ) s = (-ρ * s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have he : Real.exp (-ρ * s ^ 2 / 4) ≠ 0 := Real.exp_ne_zero _
  unfold deformation
  rw [model_inv]
  simp only [modelJ', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  field_simp

theorem model_det_pos (ρ s : ℝ) : 0 < (modelJ ρ s).det := by
  simp only [modelJ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  positivity

theorem model_tidal_trace (ρ s : ℝ) : (modelK ρ s).trace = ρ - ρ ^ 2 * s ^ 2 / 2 := by
  simp only [modelK, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem model_tidal_symm (ρ s : ℝ) : (modelK ρ s).IsSymm := by
  unfold modelK Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_one]

theorem bound_assumptions_can_hold (ρ l2 L : ℝ) (hρ : 0 < ρ) (hl : 0 < l2) (hρL : ρ * L ^ 2 ≤ 1) :
    (∀ x ∈ Icc 0 L, Deviation (modelJ ρ) (modelJ' ρ) (modelK ρ) x) ∧
    (∀ x ∈ Icc 0 L, 0 < (modelJ ρ x).det) ∧
    (∀ x ∈ Icc 0 L, (modelK ρ x).IsSymm) ∧
    (deformation (modelJ ρ) (modelJ' ρ) 0).IsSymm ∧
    ContinuousOn (fun x : ℝ => ρ * x / (8 * l2)) (Icc 0 L) ∧
    (∀ x ∈ Ioo 0 L, HasDerivAt (fun x : ℝ => ρ * x / (8 * l2)) (ρ / (8 * l2)) x) ∧
    (∀ x ∈ Ioo 0 L, ρ / (8 * l2) ≤ (modelK ρ x).trace / (4 * l2)) ∧
    ρ * 0 / (8 * l2) ≤ -expansion (modelJ ρ) (modelJ' ρ) 0 / (4 * l2) ∧
    (∀ x, 0 < x → 0 < ρ * x / (8 * l2)) ∧ (modelK ρ 0).trace ≠ 0 := by
  refine ⟨fun x _ => model_deviation ρ x, fun x _ => model_det_pos ρ x,
    fun x _ => model_tidal_symm ρ x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [model_deformation]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  · exact (continuous_const.mul continuous_id).div_const _ |>.continuousOn
  · intro x _
    have h := ((hasDerivAt_id' x).const_mul ρ).div_const (8 * l2)
    simpa using h
  · intro x hx
    rw [model_tidal_trace]
    have hx2 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
    have h1 : ρ * x ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hx2 hρ.le).trans hρL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr h1)]
  · rw [model_expansion]
    simp
  · intro x hx
    positivity
  · rw [model_tidal]
    exact hρ.ne'

/-! ## Bekenstein -/

theorem black_hole_saturates_bekenstein (G hbar c kB M : ℝ) (hc : c ≠ 0) :
    2 * π * kB * (2 * G * M / c ^ 2) * (M * c ^ 2) / (hbar * c)
      = FromAxioms.Scales.entropy G hbar c kB M := by
  unfold FromAxioms.Scales.entropy
  field_simp
  ring

theorem bekenstein_gap (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c) :
    kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3)) - 2 * π * kB * R * E / (hbar * c)
      = π * kB * R * c ^ 3 / (G * hbar) * (R - 2 * G * E / c ^ 4) := by
  field_simp

theorem bekenstein_le_area_bound_iff (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar)
    (hc : 0 < c) (hk : 0 < kB) (hR : 0 < R) :
    2 * π * kB * R * E / (hbar * c) ≤ kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3))
      ↔ 2 * G * E / c ^ 4 ≤ R := by
  have hpos : 0 < π * kB * R * c ^ 3 / (G * hbar) := by positivity
  rw [← sub_nonneg, bekenstein_gap G hbar c kB R E hG hh hc, mul_nonneg_iff_of_pos_left hpos,
    sub_nonneg]

theorem bekenstein_eq_area_bound_iff (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar)
    (hc : 0 < c) (hk : 0 < kB) (hR : 0 < R) :
    2 * π * kB * R * E / (hbar * c) = kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3))
      ↔ R = 2 * G * E / c ^ 4 := by
  have hpos : 0 < π * kB * R * c ^ 3 / (G * hbar) := by positivity
  have key := bekenstein_gap G hbar c kB R E hG hh hc
  constructor
  · intro h
    have h2 : π * kB * R * c ^ 3 / (G * hbar) * (R - 2 * G * E / c ^ 4) = 0 := by
      rw [← key, h, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hpos.ne'
    · linarith
  · intro h
    have h3 : R - 2 * G * E / c ^ 4 = 0 := by linarith
    rw [h3, mul_zero] at key
    linarith

/-! ## The calibration -/

/-- The calibration function. -/
noncomputable def calib (x z : ℝ) : ℝ := Real.log (z / (Real.sqrt (x ^ 2 + z ^ 2) + x))

theorem sqrt_add_pos (x z : ℝ) (hz : 0 < z) : 0 < Real.sqrt (x ^ 2 + z ^ 2) + x := by
  have h1 : Real.sqrt (x ^ 2) < Real.sqrt (x ^ 2 + z ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at h1
  have h2 := neg_abs_le x
  linarith

theorem calib_hasDerivAt (x z : ℝ → ℝ) (x' z' t : ℝ) (hx : HasDerivAt x x' t)
    (hz : HasDerivAt z z' t) (hpos : 0 < z t) :
    HasDerivAt (fun τ => calib (x τ) (z τ))
      ((x t * z' - z t * x') / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)) t := by
  have hr2 : 0 < x t ^ 2 + z t ^ 2 := by positivity
  have hr : 0 < Real.sqrt (x t ^ 2 + z t ^ 2) := Real.sqrt_pos.mpr hr2
  have hden : 0 < Real.sqrt (x t ^ 2 + z t ^ 2) + x t := sqrt_add_pos _ _ hpos
  have hsq : HasDerivAt (fun τ => x τ ^ 2 + z τ ^ 2) (2 * x t * x' + 2 * z t * z') t := by
    have h := (hx.pow 2).add (hz.pow 2)
    refine h.congr_deriv ?_
    simp
  have hsqrt : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + z τ ^ 2))
      ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2))) t :=
    hsq.sqrt hr2.ne'
  have hd : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ)
      ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x') t :=
    hsqrt.fun_add hx
  have hq : HasDerivAt (fun τ => z τ / (Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ))
      ((z' * (Real.sqrt (x t ^ 2 + z t ^ 2) + x t)
          - z t * ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x'))
        / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t) ^ 2) t :=
    hz.fun_div hd hden.ne'
  have hlog : HasDerivAt (fun τ => Real.log (z τ / (Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ)))
      ((z' * (Real.sqrt (x t ^ 2 + z t ^ 2) + x t)
          - z t * ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x'))
        / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t) ^ 2
        / (z t / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t))) t :=
    hq.log (div_pos hpos hden).ne'
  refine hlog.congr_deriv ?_
  have hrr : Real.sqrt (x t ^ 2 + z t ^ 2) ^ 2 = x t ^ 2 + z t ^ 2 := Real.sq_sqrt hr2.le
  generalize Real.sqrt (x t ^ 2 + z t ^ 2) = r at hr hden hrr ⊢
  field_simp
  linear_combination z' * hrr

/-- The derivative of the calibration is at most the speed of the curve. -/
theorem abs_calib_deriv_le (x z x' z' : ℝ) (hz : 0 < z) :
    |(x * z' - z * x') / (Real.sqrt (x ^ 2 + z ^ 2) * z)| ≤ Real.sqrt (x' ^ 2 + z' ^ 2) / z := by
  have hr2 : 0 < x ^ 2 + z ^ 2 := by positivity
  have hr : 0 < Real.sqrt (x ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hr2
  have hcs : |x * z' - z * x'| ≤ Real.sqrt (x ^ 2 + z ^ 2) * Real.sqrt (x' ^ 2 + z' ^ 2) := by
    rw [← Real.sqrt_mul hr2.le]
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (x * x' + z * z')]
  rw [abs_div, abs_of_pos (mul_pos hr hz), div_le_div_iff₀ (mul_pos hr hz) hz]
  calc |x * z' - z * x'| * z
      ≤ Real.sqrt (x ^ 2 + z ^ 2) * Real.sqrt (x' ^ 2 + z' ^ 2) * z :=
        mul_le_mul_of_nonneg_right hcs hz.le
    _ = Real.sqrt (x' ^ 2 + z' ^ 2) * (Real.sqrt (x ^ 2 + z ^ 2) * z) := by ring

/-- The calibration is continuous along a continuous curve in the upper half plane. -/
theorem calib_continuousOn (x z : ℝ → ℝ) (S : Set ℝ) (hxc : ContinuousOn x S)
    (hzc : ContinuousOn z S) (hpos : ∀ t ∈ S, 0 < z t) :
    ContinuousOn (fun t => calib (x t) (z t)) S := by
  unfold calib
  have hden : ContinuousOn (fun t => Real.sqrt (x t ^ 2 + z t ^ 2) + x t) S :=
    (Real.continuous_sqrt.comp_continuousOn ((hxc.pow 2).add (hzc.pow 2))).add hxc
  refine ContinuousOn.log (hzc.div hden fun t ht => (sqrt_add_pos _ _ (hpos t ht)).ne') ?_
  intro t ht
  exact (div_pos (hpos t ht) (sqrt_add_pos _ _ (hpos t ht))).ne'

/-- The change of the calibration is at most the length of the curve. -/
theorem calib_sub_le_length (x z x' z' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hxc : ContinuousOn x (Icc a b)) (hzc : ContinuousOn z (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hzd : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < z t)
    (hint : IntegrableOn (fun t => Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t) (Icc a b)) :
    |calib (x b) (z b) - calib (x a) (z a)|
      ≤ ∫ t in a..b, Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t := by
  have hcont := calib_continuousOn x z (Icc a b) hxc hzc hpos
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun τ => calib (x τ) (z τ))
      ((x t * z' t - z t * x' t) / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)) t :=
    fun t ht => calib_hasDerivAt x z (x' t) (z' t) t (hxd t ht) (hzd t ht)
      (hpos t (Ioo_subset_Icc_self ht))
  have hbound : ∀ t ∈ Ioo a b,
      |(x t * z' t - z t * x' t) / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)|
        ≤ Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t :=
    fun t ht => abs_calib_deriv_le _ _ _ _ (hpos t (Ioo_subset_Icc_self ht))
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont
    (fun t ht => (hder t ht).hasDerivWithinAt) hint
    (fun t ht => (le_abs_self _).trans (hbound t ht))
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont.neg
    (fun t ht => (hder t ht).neg.hasDerivWithinAt) hint
    (fun t ht => (neg_le_abs _).trans (hbound t ht))
  simp only [Pi.neg_apply] at h2
  rw [abs_le]
  constructor <;> linarith


/-! ## Arcs -/

/-- The length of a curve in the half plane. -/
noncomputable def hypLength (L : ℝ) (x' z' z : ℝ → ℝ) (a b : ℝ) : ℝ :=
  L * ∫ t in a..b, Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t

theorem arc_speed (R t : ℝ) (hR : 0 < R) :
    Real.sqrt ((-(R * Real.sin t)) ^ 2 + (R * Real.cos t) ^ 2) / (R * Real.sin t)
      = (Real.sin t)⁻¹ := by
  have h : (-(R * Real.sin t)) ^ 2 + (R * Real.cos t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h, Real.sqrt_sq hR.le, div_mul_eq_div_div, div_self hR.ne', one_div]

theorem calib_arc (R t : ℝ) (hR : 0 < R) :
    calib (R * Real.cos t) (R * Real.sin t) = Real.log (Real.sin t / (1 + Real.cos t)) := by
  have h : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  unfold calib
  rw [h, Real.sqrt_sq hR.le]
  congr 1
  rw [show R + R * Real.cos t = R * (1 + Real.cos t) by ring, mul_div_mul_left _ _ hR.ne']

theorem calib_arc_hasDerivAt (R t : ℝ) (hR : 0 < R) (ht : 0 < Real.sin t) :
    HasDerivAt (fun τ => calib (R * Real.cos τ) (R * Real.sin τ)) (Real.sin t)⁻¹ t := by
  have h := calib_hasDerivAt (fun τ => R * Real.cos τ) (fun τ => R * Real.sin τ)
    (R * -Real.sin t) (R * Real.cos t) t ((Real.hasDerivAt_cos t).const_mul R)
    ((Real.hasDerivAt_sin t).const_mul R) (mul_pos hR ht)
  refine h.congr_deriv ?_
  have hsq : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hsq, Real.sqrt_sq hR.le]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem arc_length_eq (L R t₁ t₂ : ℝ) (hR : 0 < R) (h1 : 0 < t₁) (h12 : t₁ ≤ t₂)
    (h2 : t₂ < π) :
    hypLength L (fun t => -(R * Real.sin t)) (fun t => R * Real.cos t)
        (fun t => R * Real.sin t) t₁ t₂
      = L * (calib (R * Real.cos t₂) (R * Real.sin t₂)
          - calib (R * Real.cos t₁) (R * Real.sin t₁)) := by
  have hsin : ∀ t ∈ Icc t₁ t₂, 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (h1.trans_le ht.1) (ht.2.trans_lt h2)
  unfold hypLength
  congr 1
  simp_rw [arc_speed R _ hR]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ => calib (R * Real.cos τ) (R * Real.sin τ)) ?_ ?_
  · intro t ht
    rw [uIcc_of_le h12] at ht
    exact calib_arc_hasDerivAt R t hR (hsin t ht)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact Real.continuous_sin.continuousOn.inv₀ fun t ht => (hsin t ht).ne'

/-- A circular arc minimizes length among curves with these endpoints and integrable speed. -/
theorem semicircle_is_shortest (L x₀ R t₁ t₂ : ℝ) (hL : 0 ≤ L) (hR : 0 < R) (h1 : 0 < t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ < π) (x z x' z' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hxc : ContinuousOn x (Icc a b)) (hzc : ContinuousOn z (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hzd : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < z t)
    (hint : IntegrableOn (fun t => Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t) (Icc a b))
    (hxa : x a = x₀ + R * Real.cos t₁) (hza : z a = R * Real.sin t₁)
    (hxb : x b = x₀ + R * Real.cos t₂) (hzb : z b = R * Real.sin t₂) :
    hypLength L (fun t => -(R * Real.sin t)) (fun t => R * Real.cos t)
        (fun t => R * Real.sin t) t₁ t₂
      ≤ hypLength L x' z' z a b := by
  have h := calib_sub_le_length (fun t => x t - x₀) z x' z' a b hab
    (hxc.sub continuousOn_const) hzc (fun t ht => (hxd t ht).sub_const x₀) hzd hpos hint
  simp only [hxa, hxb, hza, hzb, add_sub_cancel_left] at h
  rw [arc_length_eq L R t₁ t₂ hR h1 h12 h2]
  unfold hypLength
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hL

theorem log_ratio (s c : ℝ) (hs : 0 < s) (hc1 : 0 < 1 + c) (hc2 : 0 < 1 - c)
    (h : s ^ 2 + c ^ 2 = 1) :
    Real.log (s / (1 - c)) - Real.log (s / (1 + c)) = 2 * Real.log ((1 + c) / s) := by
  have h1 : ((1 + c) / s) ^ 2 = s / (1 - c) / (s / (1 + c)) := by
    field_simp
    nlinarith
  have h2 : (2 : ℝ) * Real.log ((1 + c) / s) = Real.log (((1 + c) / s) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  rw [h2, h1, Real.log_div (div_pos hs hc2).ne' (div_pos hs hc1).ne']

/-! ## The surface for an interval -/

/-- The regulated length of the arc over an interval of width `ℓ`. -/
noncomputable def surfaceLength (L ℓ ε : ℝ) : ℝ :=
  hypLength L (fun t => -(ℓ / 2 * Real.sin t)) (fun t => ℓ / 2 * Real.cos t)
    (fun t => ℓ / 2 * Real.sin t) (Real.arcsin (2 * ε / ℓ)) (π - Real.arcsin (2 * ε / ℓ))

/-- Facts about the cutoff angle. -/
theorem cutoff_angle (ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    0 < Real.arcsin (2 * ε / ℓ) ∧ Real.arcsin (2 * ε / ℓ) < π / 2 ∧
      Real.sin (Real.arcsin (2 * ε / ℓ)) = 2 * ε / ℓ ∧
      ℓ / 2 * Real.cos (Real.arcsin (2 * ε / ℓ)) = Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hq0 : 0 < 2 * ε / ℓ := by positivity
  have hq1 : 2 * ε / ℓ < 1 := (div_lt_one hℓ0).mpr hℓ
  refine ⟨Real.arcsin_pos.mpr hq0, Real.arcsin_lt_pi_div_two.mpr hq1,
    Real.sin_arcsin (by linarith) hq1.le, ?_⟩
  rw [Real.cos_arcsin]
  have h1 : ℓ / 2 = Real.sqrt ((ℓ / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
  rw [h1, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- The arc ends at height `ε` on both sides. -/
theorem surface_endpoints (ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    ℓ / 2 * Real.cos (Real.arcsin (2 * ε / ℓ)) = Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) ∧
      ℓ / 2 * Real.sin (Real.arcsin (2 * ε / ℓ)) = ε ∧
      ℓ / 2 * Real.cos (π - Real.arcsin (2 * ε / ℓ)) = -Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) ∧
      ℓ / 2 * Real.sin (π - Real.arcsin (2 * ε / ℓ)) = ε := by
  obtain ⟨-, -, hs, hc⟩ := cutoff_angle ℓ ε hε hℓ
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hz : ℓ / 2 * (2 * ε / ℓ) = ε := by
    field_simp
  refine ⟨hc, by rw [hs, hz], ?_, by rw [Real.sin_pi_sub, hs, hz]⟩
  rw [Real.cos_pi_sub, mul_neg, hc]

/-- The length of the regulated arc in closed form. -/
theorem surfaceLength_eq (L ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    surfaceLength L ℓ ε
      = 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε)) := by
  obtain ⟨ht0, ht1, hs, hc⟩ := cutoff_angle ℓ ε hε hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hR : 0 < ℓ / 2 := by positivity
  set t₀ := Real.arcsin (2 * ε / ℓ) with ht₀
  have hs0 : 0 < Real.sin t₀ := by rw [hs]; positivity
  have hc0 : 0 < Real.cos t₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hc1 : Real.cos t₀ < 1 := by
    have h := Real.sin_sq_add_cos_sq t₀
    nlinarith
  unfold surfaceLength
  rw [arc_length_eq L (ℓ / 2) t₀ (π - t₀) hR ht0 (by linarith) (by linarith),
    calib_arc _ _ hR, calib_arc _ _ hR, Real.sin_pi_sub, Real.cos_pi_sub,
    ← sub_eq_add_neg, log_ratio _ _ hs0 (by linarith) (by linarith)
      (Real.sin_sq_add_cos_sq t₀)]
  have hsq : Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) = 2 * Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) := by
    have h4 : ℓ ^ 2 - 4 * ε ^ 2 = 2 ^ 2 * (ℓ ^ 2 / 4 - ε ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have harg : (1 + Real.cos t₀) / Real.sin t₀
      = (ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε) := by
    rw [hsq, ← hc, hs]
    field_simp
  rw [harg]
  ring

/-- Removing the cutoff. -/
theorem surfaceLength_limit (L ℓ : ℝ) (hℓ : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε - 2 * L * Real.log (ℓ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt
      (fun ε : ℝ => 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ))) 0 := by
    have hg : ContinuousAt (fun ε : ℝ => (ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ)) 0 := by
      fun_prop
    have hg0 : (ℓ + Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2)) / (2 * ℓ) ≠ 0 := by
      have : 0 ≤ Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2) := Real.sqrt_nonneg _
      positivity
    exact continuousAt_const.mul (hg.log hg0)
  have h0 : 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2)) / (2 * ℓ)) = 0 := by
    have h1 : ℓ ^ 2 - 4 * (0 : ℝ) ^ 2 = ℓ ^ 2 := by ring
    rw [h1, Real.sqrt_sq hℓ.le]
    have h2 : (ℓ + ℓ) / (2 * ℓ) = 1 := by field_simp; ring
    rw [h2, Real.log_one, mul_zero]
  have htend : Tendsto
      (fun ε : ℝ => 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ)))
      (𝓝[>] 0) (𝓝 0) := by
    have := hcont.tendsto
    rw [h0] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine htend.congr' ?_
  have hmem : Ioo (0 : ℝ) (ℓ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hsqrt : 0 ≤ Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) := Real.sqrt_nonneg _
  rw [surfaceLength_eq L ℓ ε hε0 (by linarith), ← mul_sub,
    ← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp

/-! ## Entropy -/

/-- The central charge of Brown and Henneaux. -/
noncomputable def brownHenneaux (L G : ℝ) : ℝ := 3 * L / (2 * G)

theorem interval_entropy (L G ℓ ε : ℝ) (hG : G ≠ 0) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    surfaceLength L ℓ ε / (4 * G)
      = brownHenneaux L G / 3
        * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε)) := by
  rw [surfaceLength_eq L ℓ ε hε hℓ]
  unfold brownHenneaux
  field_simp
  ring

theorem interval_entropy_limit (L G ℓ : ℝ) (hG : G ≠ 0) (hℓ : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε / (4 * G)
        - brownHenneaux L G / 3 * Real.log (ℓ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h := (surfaceLength_limit L ℓ hℓ).div_const (4 * G)
  rw [zero_div] at h
  refine h.congr fun ε => ?_
  unfold brownHenneaux
  field_simp
  ring

/-- Strong subadditivity of the logarithmic interval expression for overlapping intervals. -/
theorem strong_subadditivity (κ ε a b c d : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    κ * Real.log ((c - b) / ε) + κ * Real.log ((d - a) / ε)
      ≤ κ * Real.log ((c - a) / ε) + κ * Real.log ((d - b) / ε) := by
  have h1 : 0 < (c - b) / ε := div_pos (by linarith) hε
  have h2 : 0 < (d - a) / ε := div_pos (by linarith) hε
  have h3 : 0 < (c - a) / ε := div_pos (by linarith) hε
  have h4 : 0 < (d - b) / ε := div_pos (by linarith) hε
  rw [← mul_add, ← mul_add, ← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne']
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos h1 h2) ?_) hκ
  rw [div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]

/-- The disconnected pairing is the shorter one exactly when its length product is. -/
theorem pairing_switch (ε a b c d : ℝ) (hε : 0 < ε) (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    Real.log ((b - a) / ε) + Real.log ((d - c) / ε) ≤
        Real.log ((d - a) / ε) + Real.log ((c - b) / ε) ↔
      (b - a) * (d - c) ≤ (d - a) * (c - b) := by
  have hba : 0 < b - a := by linarith
  have hdc : 0 < d - c := by linarith
  have hda : 0 < d - a := by linarith
  have hcb : 0 < c - b := by linarith
  have h1 : 0 < (b - a) / ε := div_pos hba hε
  have h2 : 0 < (d - c) / ε := div_pos hdc hε
  have h3 : 0 < (d - a) / ε := div_pos hda hε
  have h4 : 0 < (c - b) / ε := div_pos hcb hε
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4), div_mul_div_comm,
    div_mul_div_comm]
  exact div_le_div_iff_of_pos_right (mul_pos hε hε)

theorem sub_min_eq_max (x y : ℝ) : x - min x y = max 0 (x - y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- The identity behind the mutual information of two disjoint intervals in the
logarithmic formula: a number minus its minimum with another is the positive part of the
gap. It is the algebra only. `mutualInfo_eq` states the result for `mutualInfo`. -/
theorem mutual_information (κ ε a b c d : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    let disc := κ * Real.log ((b - a) / ε) + κ * Real.log ((d - c) / ε)
    let conn := κ * Real.log ((d - a) / ε) + κ * Real.log ((c - b) / ε)
    disc - min disc conn = max 0 (disc - conn) ∧ 0 ≤ disc - min disc conn := by
  intro disc conn
  have hba : 0 < b - a := by linarith
  have hdc : 0 < d - c := by linarith
  have hda : 0 < d - a := by linarith
  have hcb : 0 < c - b := by linarith
  have : 0 < (b - a) / ε := div_pos hba hε
  have : 0 < (d - c) / ε := div_pos hdc hε
  have : 0 < (d - a) / ε := div_pos hda hε
  have : 0 < (c - b) / ε := div_pos hcb hε
  have : 0 ≤ κ := hκ
  refine ⟨sub_min_eq_max disc conn, ?_⟩
  rw [sub_min_eq_max]
  exact le_max_left 0 (disc - conn)

/-- The entropy of the union of two disjoint intervals `[a, b]` and `[c, d]` under the
Ryu-Takayanagi rule in its logarithmic form. The minimum runs over the two noncrossing
ways of joining the four endpoints in pairs by semicircles. Restricting to these pairings
is an input. `crossing_pairing_longer` shows that the remaining, crossing pairing is never
shorter, but curves that do not pair the endpoints by semicircles are not compared. -/
noncomputable def unionEntropy (κ ε a b c d : ℝ) : ℝ :=
  min (κ * Real.log ((b - a) / ε) + κ * Real.log ((d - c) / ε))
    (κ * Real.log ((d - a) / ε) + κ * Real.log ((c - b) / ε))

/-- The mutual information `S(A) + S(B) - S(AB)` of two disjoint intervals, with each
single interval given by its own arc and the union by `unionEntropy`. -/
noncomputable def mutualInfo (κ ε a b c d : ℝ) : ℝ :=
  κ * Real.log ((b - a) / ε) + κ * Real.log ((d - c) / ε) - unionEntropy κ ε a b c d

/-- **Mutual information of two intervals.** It is `κ` times the positive part of the
logarithm of `(b - a)(d - c) / ((d - a)(c - b))`, and it does not depend on the cutoff. -/
theorem mutualInfo_eq (κ ε a b c d : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    mutualInfo κ ε a b c d =
      κ * max 0 (Real.log ((b - a) * (d - c) / ((d - a) * (c - b)))) := by
  have h1 : 0 < (b - a) / ε := div_pos (by linarith) hε
  have h2 : 0 < (d - c) / ε := div_pos (by linarith) hε
  have h3 : 0 < (d - a) / ε := div_pos (by linarith) hε
  have h4 : 0 < (c - b) / ε := div_pos (by linarith) hε
  have hgap : κ * Real.log ((b - a) / ε) + κ * Real.log ((d - c) / ε) -
      (κ * Real.log ((d - a) / ε) + κ * Real.log ((c - b) / ε)) =
      κ * Real.log ((b - a) * (d - c) / ((d - a) * (c - b))) := by
    rw [← mul_add, ← mul_add, ← mul_sub, ← Real.log_mul h1.ne' h2.ne',
      ← Real.log_mul h3.ne' h4.ne', ← Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne']
    congr 2
    field_simp
  rw [mutualInfo, unionEntropy, sub_min_eq_max, hgap, mul_max_of_nonneg _ _ hκ, mul_zero]

/-- **When two intervals share information.** For `κ > 0` the mutual information is
positive exactly when the cross ratio `(b - a)(d - c) / ((c - a)(d - b))` exceeds one half.
The proof uses Ptolemy's identity `(c - a)(d - b) = (b - a)(d - c) + (d - a)(c - b)`. -/
theorem mutualInfo_pos_iff (κ ε a b c d : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    0 < mutualInfo κ ε a b c d ↔ (c - a) * (d - b) < 2 * ((b - a) * (d - c)) := by
  have hp : 0 < (d - a) * (c - b) := mul_pos (by linarith) (by linarith)
  have hq : 0 < (b - a) * (d - c) := mul_pos (by linarith) (by linarith)
  have ptolemy : (c - a) * (d - b) = (b - a) * (d - c) + (d - a) * (c - b) := by ring
  rw [mutualInfo_eq κ ε a b c d hκ.le hε hab hbc hcd, mul_pos_iff_of_pos_left hκ,
    lt_max_iff, lt_self_iff_false, false_or, Real.log_pos_iff (div_pos hq hp).le,
    one_lt_div hp, ptolemy]
  constructor <;> intro h <;> linarith

/-- **The crossing pairing is never shorter.** Joining `a` to `c` and `b` to `d` gives a
logarithmic length at least that of either noncrossing pairing, so `unionEntropy` is also
the least over all three ways of pairing the four endpoints. The reason is Ptolemy's
identity `(c - a)(d - b) = (b - a)(d - c) + (d - a)(c - b)`. -/
theorem crossing_pairing_longer (κ ε a b c d : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    max (κ * Real.log ((b - a) / ε) + κ * Real.log ((d - c) / ε))
        (κ * Real.log ((d - a) / ε) + κ * Real.log ((c - b) / ε)) ≤
      κ * Real.log ((c - a) / ε) + κ * Real.log ((d - b) / ε) := by
  have hpos : ∀ x y : ℝ, x < y → 0 < (y - x) / ε := fun x y h => div_pos (by linarith) hε
  have key : ∀ p q r s : ℝ, 0 < p → 0 < q → 0 < r → 0 < s → p * q ≤ r * s →
      κ * Real.log p + κ * Real.log q ≤ κ * Real.log r + κ * Real.log s := by
    intro p q r s hp hq hr hs h
    rw [← mul_add, ← mul_add, ← Real.log_mul hp.ne' hq.ne', ← Real.log_mul hr.ne' hs.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hp hq) h) hκ
  have hca := hpos a c (hab.trans hbc)
  have hdb := hpos b d (hbc.trans hcd)
  have hε2 : 0 < ε * ε := mul_pos hε hε
  refine max_le (key _ _ _ _ (hpos a b hab) (hpos c d hcd) hca hdb ?_)
    (key _ _ _ _ (hpos a d (hab.trans (hbc.trans hcd))) (hpos b c hbc) hca hdb ?_)
  · rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right hε2]
    nlinarith [mul_pos (sub_pos.mpr (hab.trans (hbc.trans hcd))) (sub_pos.mpr hbc)]
  · rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right hε2]
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]

/-- The product form of three-interval monogamy. Each factor is a length product
of one noncrossing pairing, and the last minimum runs over all five. -/
theorem monogamy_products (a g b h c : ℝ) (ha : 0 < a) (hg : 0 < g) (hb : 0 < b)
    (hh : 0 < h) (hc : 0 < c) :
    min (a * b) ((a + g + b) * g) *
        min (a * c) ((a + g + b + h + c) * (g + b + h)) *
        min (b * c) ((b + h + c) * h) ≥
      a * b * c * min (min (min (min (a * b * c) ((a + g + b) * g * c))
          (a * (b + h + c) * h)) ((a + g + b + h + c) * g * h))
        ((a + g + b + h + c) * (g + b + h) * b) := by
  set ℓ14 : ℝ := a + g + b
  set ℓ25 : ℝ := g + b + h
  set ℓ36 : ℝ := b + h + c
  set ℓ16 : ℝ := a + g + b + h + c
  set m5 : ℝ := min (min (min (min (a * b * c) (ℓ14 * g * c)) (a * ℓ36 * h))
      (ℓ16 * g * h)) (ℓ16 * ℓ25 * b)
  have h14 : 0 < ℓ14 := by linarith
  have h25 : 0 < ℓ25 := by linarith
  have h36 : 0 < ℓ36 := by linarith
  have h16 : 0 < ℓ16 := by linarith
  have m5_1 : m5 ≤ a * b * c := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
  have m5_2 : m5 ≤ ℓ14 * g * c := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
  have m5_3 : m5 ≤ a * ℓ36 * h := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m5_4 : m5 ≤ ℓ16 * g * h := by
    simp only [m5]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have m5_5 : m5 ≤ ℓ16 * ℓ25 * b := by
    simp only [m5]
    exact min_le_right _ _
  have finish (x y z p : ℝ) (hx : min (a * b) (ℓ14 * g) = x)
      (hy : min (a * c) (ℓ16 * ℓ25) = y) (hz : min (b * c) (ℓ36 * h) = z)
      (hp : m5 ≤ p) (hcmp : a * b * c * p ≤ x * y * z) :
      min (a * b) (ℓ14 * g) * min (a * c) (ℓ16 * ℓ25) * min (b * c) (ℓ36 * h) ≥
        a * b * c * m5 := by
    rw [hx, hy, hz]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hcmp
  have span : ℓ14 * ℓ36 ≥ b * ℓ16 := by
    simp only [ℓ14, ℓ36, ℓ16]
    nlinarith
  have across : ℓ14 * ℓ25 ≥ a * h := by
    simp only [ℓ14, ℓ25]
    nlinarith
  have gaps : ℓ25 * ℓ36 ≥ c * g := by
    simp only [ℓ25, ℓ36]
    nlinarith
  have long : ℓ14 * ℓ25 * ℓ36 ≥ a * b * c := by
    have hb25 : b ≤ ℓ25 := by simp only [ℓ25]; linarith
    have hc36 : c ≤ ℓ36 := by simp only [ℓ36]; linarith
    have ha14 : a ≤ ℓ14 := by simp only [ℓ14]; linarith
    calc
      a * b * c ≤ ℓ14 * b * c := by gcongr
      _ ≤ ℓ14 * ℓ25 * c := by gcongr
      _ ≤ ℓ14 * ℓ25 * ℓ36 := by gcongr
  rcases le_total (a * b) (ℓ14 * g) with hAB | hAB
  · rcases le_total (b * c) (ℓ36 * h) with hBC | hBC
    · rcases le_total (a * c) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (a * b) (a * c) (b * c) (a * b * c) (min_eq_left hAB)
          (min_eq_left hAC) (min_eq_left hBC) m5_1 (by apply le_of_eq; ring)
      · exact finish (a * b) (ℓ16 * ℓ25) (b * c) (ℓ16 * ℓ25 * b) (min_eq_left hAB)
          (min_eq_right hAC) (min_eq_left hBC) m5_5 (by apply le_of_eq; ring)
    · rcases le_total (a * c) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (a * b) (a * c) (ℓ36 * h) (a * ℓ36 * h) (min_eq_left hAB)
          (min_eq_left hAC) (min_eq_right hBC) m5_3 (by apply le_of_eq; ring)
      · apply finish (a * b) (ℓ16 * ℓ25) (ℓ36 * h) (ℓ16 * g * h) (min_eq_left hAB)
          (min_eq_right hAC) (min_eq_right hBC) m5_4
        calc
          a * b * c * (ℓ16 * g * h) = a * b * ℓ16 * h * (c * g) := by ring
          _ ≤ a * b * ℓ16 * h * (ℓ25 * ℓ36) :=
            mul_le_mul_of_nonneg_left gaps (by positivity)
          _ = (a * b) * (ℓ16 * ℓ25) * (ℓ36 * h) := by ring
  · rcases le_total (b * c) (ℓ36 * h) with hBC | hBC
    · rcases le_total (a * c) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (ℓ14 * g) (a * c) (b * c) (ℓ14 * g * c) (min_eq_right hAB)
          (min_eq_left hAC) (min_eq_left hBC) m5_2 (by apply le_of_eq; ring)
      · apply finish (ℓ14 * g) (ℓ16 * ℓ25) (b * c) (ℓ16 * g * h) (min_eq_right hAB)
          (min_eq_right hAC) (min_eq_left hBC) m5_4
        calc
          a * b * c * (ℓ16 * g * h) = b * c * ℓ16 * g * (a * h) := by ring
          _ ≤ b * c * ℓ16 * g * (ℓ14 * ℓ25) :=
            mul_le_mul_of_nonneg_left across (by positivity)
          _ = (ℓ14 * g) * (ℓ16 * ℓ25) * (b * c) := by ring
    · rcases le_total (a * c) (ℓ16 * ℓ25) with hAC | hAC
      · apply finish (ℓ14 * g) (a * c) (ℓ36 * h) (ℓ16 * g * h) (min_eq_right hAB)
          (min_eq_left hAC) (min_eq_right hBC) m5_4
        calc
          a * b * c * (ℓ16 * g * h) = a * c * g * h * (b * ℓ16) := by ring
          _ ≤ a * c * g * h * (ℓ14 * ℓ36) :=
            mul_le_mul_of_nonneg_left span (by positivity)
          _ = (ℓ14 * g) * (a * c) * (ℓ36 * h) := by ring
      · apply finish (ℓ14 * g) (ℓ16 * ℓ25) (ℓ36 * h) (ℓ16 * g * h)
          (min_eq_right hAB) (min_eq_right hAC) (min_eq_right hBC) m5_4
        calc
          a * b * c * (ℓ16 * g * h) = ℓ16 * g * h * (a * b * c) := by ring
          _ ≤ ℓ16 * g * h * (ℓ14 * ℓ25 * ℓ36) :=
            mul_le_mul_of_nonneg_left long (by positivity)
          _ = (ℓ14 * g) * (ℓ16 * ℓ25) * (ℓ36 * h) := by ring

/-- Monogamy for three disjoint intervals on the line. `x1 < x2` bounds the first
interval, and likewise for the next two. The union is the minimum of the five
noncrossing pairings of the six endpoints. -/
theorem three_region_monogamy (κ ε x1 x2 x3 x4 x5 x6 : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5) (h56 : x5 < x6) :
    let chord (u v : ℝ) := κ * Real.log ((v - u) / ε)
    let sA := chord x1 x2
    let sB := chord x3 x4
    let sC := chord x5 x6
    let sAB := min (sA + sB) (chord x1 x4 + chord x2 x3)
    let sBC := min (sB + sC) (chord x3 x6 + chord x4 x5)
    let sAC := min (sA + sC) (chord x1 x6 + chord x2 x5)
    let sABC := min (min (min (min (sA + sB + sC) (chord x1 x4 + chord x2 x3 + sC))
        (sA + chord x3 x6 + chord x4 x5)) (chord x1 x6 + chord x2 x3 + chord x4 x5))
        (chord x1 x6 + chord x2 x5 + sB)
    sAB + sAC + sBC ≥ sA + sB + sC + sABC := by
  intro chord sA sB sC sAB sBC sAC sABC
  set a : ℝ := x2 - x1
  set g : ℝ := x3 - x2
  set b : ℝ := x4 - x3
  set h : ℝ := x5 - x4
  set c : ℝ := x6 - x5
  have ha : 0 < a := by linarith
  have hg : 0 < g := by linarith
  have hb : 0 < b := by linarith
  have hh : 0 < h := by linarith
  have hc : 0 < c := by linarith
  set ℓ14 : ℝ := a + g + b
  set ℓ25 : ℝ := g + b + h
  set ℓ36 : ℝ := b + h + c
  set ℓ16 : ℝ := a + g + b + h + c
  have h14 : 0 < ℓ14 := by linarith
  have h25 : 0 < ℓ25 := by linarith
  have h36 : 0 < ℓ36 := by linarith
  have h16 : 0 < ℓ16 := by linarith
  have h14x : ℓ14 = x4 - x1 := by simp only [ℓ14, a, g, b]; ring
  have h25x : ℓ25 = x5 - x2 := by simp only [ℓ25, g, b, h]; ring
  have h36x : ℓ36 = x6 - x3 := by simp only [ℓ36, b, h, c]; ring
  have h16x : ℓ16 = x6 - x1 := by simp only [ℓ16, a, g, b, h, c]; ring
  have key := monogamy_products a g b h c ha hg hb hh hc
  have same (u v p : ℝ) (hp : p = v - u) (h0 : 0 < p) :
      chord u v = κ * (Real.log p - Real.log ε) := by
    have hv : v - u ≠ 0 := by rw [← hp]; exact h0.ne'
    simp only [chord, hp, Real.log_div hv hε.ne']
  have cA : sA = κ * (Real.log a - Real.log ε) := same x1 x2 a rfl ha
  have cB : sB = κ * (Real.log b - Real.log ε) := same x3 x4 b rfl hb
  have cC : sC = κ * (Real.log c - Real.log ε) := same x5 x6 c rfl hc
  have cG : chord x2 x3 = κ * (Real.log g - Real.log ε) := same x2 x3 g rfl hg
  have cH : chord x4 x5 = κ * (Real.log h - Real.log ε) := same x4 x5 h rfl hh
  have c14 : chord x1 x4 = κ * (Real.log ℓ14 - Real.log ε) :=
    same x1 x4 ℓ14 h14x h14
  have c25 : chord x2 x5 = κ * (Real.log ℓ25 - Real.log ε) :=
    same x2 x5 ℓ25 h25x h25
  have c36 : chord x3 x6 = κ * (Real.log ℓ36 - Real.log ε) :=
    same x3 x6 ℓ36 h36x h36
  have c16 : chord x1 x6 = κ * (Real.log ℓ16 - Real.log ε) :=
    same x1 x6 ℓ16 h16x h16
  set δ : ℝ := Real.log ε
  have two (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      κ * (Real.log p - δ) + κ * (Real.log q - δ) =
        κ * (Real.log (p * q) - 2 * δ) := by
    rw [Real.log_mul hp.ne' hq.ne']
    ring
  have three (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
      κ * (Real.log p - δ) + κ * (Real.log q - δ) + κ * (Real.log r - δ) =
        κ * (Real.log (p * q * r) - 3 * δ) := by
    rw [Real.log_mul (mul_pos hp hq).ne' hr.ne', Real.log_mul hp.ne' hq.ne']
    ring
  have logMin (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      min (Real.log p) (Real.log q) = Real.log (min p q) := by
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq, min_eq_left ((Real.log_le_log_iff hp hq).2 hpq)]
    · rw [min_eq_right hpq, min_eq_right ((Real.log_le_log_iff hq hp).2 hpq)]
  have mulMin (x y : ℝ) : min (κ * x) (κ * y) = κ * min x y := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, min_eq_left (mul_le_mul_of_nonneg_left hxy hκ)]
    · rw [min_eq_right hxy, min_eq_right (mul_le_mul_of_nonneg_left hxy hκ)]
  have pack3 (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      min (κ * (Real.log p - 3 * δ)) (κ * (Real.log q - 3 * δ)) =
        κ * (Real.log (min p q) - 3 * δ) := by
    rw [mulMin, min_sub_sub_right, logMin p q hp hq]
  set pAB : ℝ := min (a * b) (ℓ14 * g)
  set pAC : ℝ := min (a * c) (ℓ16 * ℓ25)
  set pBC : ℝ := min (b * c) (ℓ36 * h)
  set p1 : ℝ := a * b * c
  set p2 : ℝ := ℓ14 * g * c
  set p3 : ℝ := a * ℓ36 * h
  set p4 : ℝ := ℓ16 * g * h
  set p5 : ℝ := ℓ16 * ℓ25 * b
  set pABC : ℝ := min (min (min (min p1 p2) p3) p4) p5
  have hAB0 : 0 < pAB := lt_min (mul_pos ha hb) (mul_pos h14 hg)
  have hAC0 : 0 < pAC := lt_min (mul_pos ha hc) (mul_pos h16 h25)
  have hBC0 : 0 < pBC := lt_min (mul_pos hb hc) (mul_pos h36 hh)
  have h10 : 0 < p1 := mul_pos (mul_pos ha hb) hc
  have h20 : 0 < p2 := mul_pos (mul_pos h14 hg) hc
  have h30 : 0 < p3 := mul_pos (mul_pos ha h36) hh
  have h40 : 0 < p4 := mul_pos (mul_pos h16 hg) hh
  have h50 : 0 < p5 := mul_pos (mul_pos h16 h25) hb
  have hAB : sAB = κ * (Real.log pAB - 2 * δ) := by
    simp only [sAB, pAB, cA, cB, c14, cG]
    rw [two a b ha hb, two ℓ14 g h14 hg, mulMin, min_sub_sub_right,
      logMin (a * b) (ℓ14 * g) (mul_pos ha hb) (mul_pos h14 hg)]
  have hAC : sAC = κ * (Real.log pAC - 2 * δ) := by
    simp only [sAC, pAC, cA, cC, c16, c25]
    rw [two a c ha hc, two ℓ16 ℓ25 h16 h25, mulMin, min_sub_sub_right,
      logMin (a * c) (ℓ16 * ℓ25) (mul_pos ha hc) (mul_pos h16 h25)]
  have hBC : sBC = κ * (Real.log pBC - 2 * δ) := by
    simp only [sBC, pBC, cB, cC, c36, cH]
    rw [two b c hb hc, two ℓ36 h h36 hh, mulMin, min_sub_sub_right,
      logMin (b * c) (ℓ36 * h) (mul_pos hb hc) (mul_pos h36 hh)]
  have e1 : sA + sB + sC = κ * (Real.log p1 - 3 * δ) := by
    simp only [p1, cA, cB, cC]
    exact three a b c ha hb hc
  have e2 : chord x1 x4 + chord x2 x3 + sC = κ * (Real.log p2 - 3 * δ) := by
    simp only [p2, c14, cG, cC]
    exact three ℓ14 g c h14 hg hc
  have e3 : sA + chord x3 x6 + chord x4 x5 = κ * (Real.log p3 - 3 * δ) := by
    simp only [p3, cA, c36, cH]
    exact three a ℓ36 h ha h36 hh
  have e4 : chord x1 x6 + chord x2 x3 + chord x4 x5 =
      κ * (Real.log p4 - 3 * δ) := by
    simp only [p4, c16, cG, cH]
    exact three ℓ16 g h h16 hg hh
  have e5 : chord x1 x6 + chord x2 x5 + sB = κ * (Real.log p5 - 3 * δ) := by
    simp only [p5, c16, c25, cB]
    exact three ℓ16 ℓ25 b h16 h25 hb
  have hABC : sABC = κ * (Real.log pABC - 3 * δ) := by
    simp only [sABC, pABC, e1, e2, e3, e4, e5]
    have h12 : 0 < min p1 p2 := lt_min h10 h20
    have h123 : 0 < min (min p1 p2) p3 := lt_min h12 h30
    have h1234 : 0 < min (min (min p1 p2) p3) p4 := lt_min h123 h40
    rw [pack3 p1 p2 h10 h20, pack3 (min p1 p2) p3 h12 h30,
      pack3 (min (min p1 p2) p3) p4 h123 h40,
      pack3 (min (min (min p1 p2) p3) p4) p5 h1234 h50]
  rw [hAB, hAC, hBC, e1, hABC]
  have gatherL :
      κ * (Real.log pAB - 2 * δ) + κ * (Real.log pAC - 2 * δ) +
          κ * (Real.log pBC - 2 * δ) =
        κ * (Real.log (pAB * pAC * pBC) - 6 * δ) := by
    rw [Real.log_mul (mul_pos hAB0 hAC0).ne' hBC0.ne',
      Real.log_mul hAB0.ne' hAC0.ne']
    ring
  have hpABC : 0 < pABC := by
    simp only [pABC]
    exact lt_min (lt_min (lt_min (lt_min h10 h20) h30) h40) h50
  have gatherR :
      κ * (Real.log p1 - 3 * δ) + κ * (Real.log pABC - 3 * δ) =
        κ * (Real.log (p1 * pABC) - 6 * δ) := by
    rw [Real.log_mul h10.ne' hpABC.ne']
    ring
  rw [gatherL, gatherR]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine sub_le_sub_right (Real.log_le_log (mul_pos h10 hpABC) ?_) _
  simpa [pAB, pAC, pBC, p1, pABC, ℓ14, ℓ25, ℓ36, ℓ16] using key

/-! ## Regulated pairings -/

/-- The factor inside the regulated length, `ℓ + √(ℓ² - 4ε²)`. -/
noncomputable def regFactor (ε ℓ : ℝ) : ℝ :=
  ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)

theorem regFactor_eq_exp (ε ℓ : ℝ) (hε : 0 < ε) (hℓ : 2 * ε ≤ ℓ) :
    regFactor ε ℓ = 2 * ε * Real.exp (Real.arcosh (ℓ / (2 * ε))) := by
  have h1 : 1 ≤ ℓ / (2 * ε) := (one_le_div₀ (by positivity)).mpr hℓ
  have hnn : 0 ≤ ℓ ^ 2 - 4 * ε ^ 2 := by nlinarith
  unfold regFactor
  rw [Real.exp_arcosh h1]
  have hsq : (ℓ / (2 * ε)) ^ 2 - 1 = (ℓ ^ 2 - 4 * ε ^ 2) / (2 * ε) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_div hnn, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ε)]
  field_simp

theorem regFactor_pos (ε ℓ : ℝ) (hε : 0 < ε) (hℓ : 2 * ε ≤ ℓ) :
    0 < regFactor ε ℓ := by
  rw [regFactor_eq_exp ε ℓ hε hℓ]
  positivity

/-- `arcosh` is concave on `[1, ∞)` because its derivative decreases there. -/
theorem concaveOn_arcosh : ConcaveOn ℝ (Ici 1) Real.arcosh := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 1) continuousOn_arcosh ?_ ?_
  · rw [interior_Ici]
    exact differentiableOn_arcosh
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx1 : 1 < x := hx
    have hy1 : 1 < y := hy
    rw [(hasDerivAt_arcosh hx).deriv, (hasDerivAt_arcosh hy).deriv]
    have hxsq : 0 < x ^ 2 - 1 := by nlinarith [hx1]
    have hle : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith [hx1, hy1, hxy]
    exact inv_anti₀ (Real.sqrt_pos.mpr hxsq) hle

/-- A concave function gains less over a later interval of the same length. -/
theorem concave_increment {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f) {a b h : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hah : a + h ∈ s) (hbh : b + h ∈ s) (hab : a ≤ b)
    (hh : 0 ≤ h) : f (b + h) - f b ≤ f (a + h) - f a := by
  rcases hab.eq_or_lt with rfl | hab
  · linarith
  rcases hh.eq_or_lt with rfl | hh
  · simp
  set d : ℝ := h + (b - a)
  have hd : 0 < d := by linarith
  set lam : ℝ := h / d
  have hlam0 : 0 ≤ lam := div_nonneg hh.le hd.le
  have hlam1 : 0 ≤ 1 - lam := by
    rw [sub_nonneg, div_le_one hd]
    linarith
  have hsum : lam + (1 - lam) = 1 := by ring
  have hb_comb : lam * a + (1 - lam) * (b + h) = b := by
    unfold lam
    field_simp [hd.ne']
    ring
  have hah_comb : lam * (b + h) + (1 - lam) * a = a + h := by
    unfold lam
    field_simp [hd.ne']
    ring
  have hfb := hf.2 ha hbh hlam0 hlam1 hsum
  have hfah := hf.2 hbh ha hlam0 hlam1 hsum
  simp only [smul_eq_mul] at hfb hfah
  rw [hb_comb] at hfb
  rw [hah_comb] at hfah
  linarith

theorem regFactor_mono (ε : ℝ) (hε : 0 < ε) : MonotoneOn (regFactor ε) (Ici (2 * ε)) := by
  intro x hx y hy hxy
  rw [regFactor_eq_exp ε x hε hx, regFactor_eq_exp ε y hε hy]
  have hx0 : 0 < x / (2 * ε) :=
    div_pos (lt_of_lt_of_le (by positivity : 0 < 2 * ε) (mem_Ici.mp hx)) (by positivity)
  have hy0 : 0 < y / (2 * ε) :=
    div_pos (lt_of_lt_of_le (by positivity : 0 < 2 * ε) (mem_Ici.mp hy)) (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact (Real.arcosh_le_arcosh hx0 hy0).mpr (div_le_div_of_nonneg_right hxy (by positivity))

theorem regFactor_le (ε x y : ℝ) (hε : 0 < ε) (hx : 2 * ε ≤ x) (hxy : x ≤ y) :
    regFactor ε x ≤ regFactor ε y :=
  regFactor_mono ε hε (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) hxy

/-- `regFactor` of a middle width times the long span is at most the two overlaps. -/
theorem regFactor_span (ε x y z : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : 2 * ε ≤ y) :
    regFactor ε y * regFactor ε (x + y + z) ≤
      regFactor ε (x + y) * regFactor ε (y + z) := by
  have hxy : 2 * ε ≤ x + y := by linarith
  have hyz : 2 * ε ≤ y + z := by linarith
  have hxyz : 2 * ε ≤ x + y + z := by linarith
  rw [regFactor_eq_exp ε y hε hy, regFactor_eq_exp ε (x + y + z) hε hxyz,
    regFactor_eq_exp ε (x + y) hε hxy, regFactor_eq_exp ε (y + z) hε hyz]
  set kap : ℝ := 2 * ε
  have hkap : 0 < kap := by positivity
  have hmul (p q : ℝ) :
      kap * Real.exp p * (kap * Real.exp q) = kap ^ 2 * Real.exp (p + q) := by
    rw [Real.exp_add]
    ring
  rw [hmul, hmul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  set a0 : ℝ := y / kap
  set b0 : ℝ := (x + y) / kap
  set h0 : ℝ := z / kap
  have ha0 : 1 ≤ a0 := (one_le_div₀ hkap).mpr hy
  have hb0 : 1 ≤ b0 := (one_le_div₀ hkap).mpr hxy
  have ha_sum : a0 + h0 = (y + z) / kap := by
    simp only [a0, h0]
    exact (add_div y z kap).symm
  have hb_sum : b0 + h0 = (x + y + z) / kap := by
    simp only [b0, h0]
    exact (add_div (x + y) z kap).symm
  have hah : 1 ≤ a0 + h0 := by
    rw [ha_sum]
    exact (one_le_div₀ hkap).mpr hyz
  have hbh : 1 ≤ b0 + h0 := by
    rw [hb_sum]
    exact (one_le_div₀ hkap).mpr hxyz
  have hab0 : a0 ≤ b0 := by
    rw [div_le_div_iff_of_pos_right hkap]
    linarith
  have hh0 : 0 ≤ h0 := by positivity
  have hinc := concave_increment concaveOn_arcosh (mem_Ici.mpr ha0) (mem_Ici.mpr hb0)
    (mem_Ici.mpr hah) (mem_Ici.mpr hbh) hab0 hh0
  rw [← ha_sum, ← hb_sum]
  linarith

theorem surfaceLength_factor (L ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    surfaceLength L ℓ ε =
      2 * L * (Real.log (regFactor ε ℓ) - Real.log (2 * ε)) := by
  have hsqrt : 0 ≤ Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) := Real.sqrt_nonneg _
  have hpos : 0 < ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) := by linarith
  unfold regFactor
  rw [surfaceLength_eq L ℓ ε hε hℓ, Real.log_div hpos.ne' (by positivity)]

/-- The product inequality behind three-interval monogamy, once four comparisons hold. -/
theorem monogamy_of_bounds (A G B H C ℓ14 ℓ25 ℓ36 ℓ16 : ℝ) (hA : 0 < A) (hG : 0 < G)
    (hB : 0 < B) (hH : 0 < H) (hC : 0 < C) (_h14 : 0 < ℓ14) (_h25 : 0 < ℓ25)
    (_h36 : 0 < ℓ36)
    (h16 : 0 < ℓ16) (span : ℓ14 * ℓ36 ≥ B * ℓ16) (across : ℓ14 * ℓ25 ≥ A * H)
    (gaps : ℓ25 * ℓ36 ≥ C * G) (long : ℓ14 * ℓ25 * ℓ36 ≥ A * B * C) :
    min (A * B) (ℓ14 * G) * min (A * C) (ℓ16 * ℓ25) * min (B * C) (ℓ36 * H) ≥
      A * B * C * min (min (min (min (A * B * C) (ℓ14 * G * C)) (A * ℓ36 * H))
        (ℓ16 * G * H)) (ℓ16 * ℓ25 * B) := by
  set m5 : ℝ := min (min (min (min (A * B * C) (ℓ14 * G * C)) (A * ℓ36 * H))
      (ℓ16 * G * H)) (ℓ16 * ℓ25 * B)
  have m5_1 : m5 ≤ A * B * C := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
  have m5_2 : m5 ≤ ℓ14 * G * C := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
  have m5_3 : m5 ≤ A * ℓ36 * H := by
    simp only [m5]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m5_4 : m5 ≤ ℓ16 * G * H := by
    simp only [m5]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have m5_5 : m5 ≤ ℓ16 * ℓ25 * B := by
    simp only [m5]
    exact min_le_right _ _
  have finish (x y z p : ℝ) (hx : min (A * B) (ℓ14 * G) = x)
      (hy : min (A * C) (ℓ16 * ℓ25) = y) (hz : min (B * C) (ℓ36 * H) = z)
      (hp : m5 ≤ p) (hcmp : A * B * C * p ≤ x * y * z) :
      min (A * B) (ℓ14 * G) * min (A * C) (ℓ16 * ℓ25) * min (B * C) (ℓ36 * H) ≥
        A * B * C * m5 := by
    rw [hx, hy, hz]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hcmp
  rcases le_total (A * B) (ℓ14 * G) with hAB | hAB
  · rcases le_total (B * C) (ℓ36 * H) with hBC | hBC
    · rcases le_total (A * C) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (A * B) (A * C) (B * C) (A * B * C) (min_eq_left hAB)
          (min_eq_left hAC) (min_eq_left hBC) m5_1 (by apply le_of_eq; ring)
      · exact finish (A * B) (ℓ16 * ℓ25) (B * C) (ℓ16 * ℓ25 * B) (min_eq_left hAB)
          (min_eq_right hAC) (min_eq_left hBC) m5_5 (by apply le_of_eq; ring)
    · rcases le_total (A * C) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (A * B) (A * C) (ℓ36 * H) (A * ℓ36 * H) (min_eq_left hAB)
          (min_eq_left hAC) (min_eq_right hBC) m5_3 (by apply le_of_eq; ring)
      · apply finish (A * B) (ℓ16 * ℓ25) (ℓ36 * H) (ℓ16 * G * H) (min_eq_left hAB)
          (min_eq_right hAC) (min_eq_right hBC) m5_4
        calc
          A * B * C * (ℓ16 * G * H) = A * B * ℓ16 * H * (C * G) := by ring
          _ ≤ A * B * ℓ16 * H * (ℓ25 * ℓ36) :=
            mul_le_mul_of_nonneg_left gaps (by positivity)
          _ = (A * B) * (ℓ16 * ℓ25) * (ℓ36 * H) := by ring
  · rcases le_total (B * C) (ℓ36 * H) with hBC | hBC
    · rcases le_total (A * C) (ℓ16 * ℓ25) with hAC | hAC
      · exact finish (ℓ14 * G) (A * C) (B * C) (ℓ14 * G * C) (min_eq_right hAB)
          (min_eq_left hAC) (min_eq_left hBC) m5_2 (by apply le_of_eq; ring)
      · apply finish (ℓ14 * G) (ℓ16 * ℓ25) (B * C) (ℓ16 * G * H) (min_eq_right hAB)
          (min_eq_right hAC) (min_eq_left hBC) m5_4
        calc
          A * B * C * (ℓ16 * G * H) = B * C * ℓ16 * G * (A * H) := by ring
          _ ≤ B * C * ℓ16 * G * (ℓ14 * ℓ25) :=
            mul_le_mul_of_nonneg_left across (by positivity)
          _ = (ℓ14 * G) * (ℓ16 * ℓ25) * (B * C) := by ring
    · rcases le_total (A * C) (ℓ16 * ℓ25) with hAC | hAC
      · apply finish (ℓ14 * G) (A * C) (ℓ36 * H) (ℓ16 * G * H) (min_eq_right hAB)
          (min_eq_left hAC) (min_eq_right hBC) m5_4
        calc
          A * B * C * (ℓ16 * G * H) = A * C * G * H * (B * ℓ16) := by ring
          _ ≤ A * C * G * H * (ℓ14 * ℓ36) :=
            mul_le_mul_of_nonneg_left span (by positivity)
          _ = (ℓ14 * G) * (A * C) * (ℓ36 * H) := by ring
      · apply finish (ℓ14 * G) (ℓ16 * ℓ25) (ℓ36 * H) (ℓ16 * G * H)
          (min_eq_right hAB) (min_eq_right hAC) (min_eq_right hBC) m5_4
        calc
          A * B * C * (ℓ16 * G * H) = ℓ16 * G * H * (A * B * C) := by ring
          _ ≤ ℓ16 * G * H * (ℓ14 * ℓ25 * ℓ36) :=
            mul_le_mul_of_nonneg_left long (by positivity)
          _ = (ℓ14 * G) * (ℓ16 * ℓ25) * (ℓ36 * H) := by ring

/-- The five noncrossing pairings, with each width replaced by `regFactor`. -/
theorem monogamy_products_reg (ε a g b h c : ℝ) (hε : 0 < ε) (ha : 2 * ε < a)
    (hg : 2 * ε < g) (hb : 2 * ε < b) (hh : 2 * ε < h) (hc : 2 * ε < c) :
    let U := regFactor ε
    min (U a * U b) (U (a + g + b) * U g) *
        min (U a * U c) (U (a + g + b + h + c) * U (g + b + h)) *
        min (U b * U c) (U (b + h + c) * U h) ≥
      U a * U b * U c * min (min (min (min (U a * U b * U c)
          (U (a + g + b) * U g * U c)) (U a * U (b + h + c) * U h))
        (U (a + g + b + h + c) * U g * U h))
        (U (a + g + b + h + c) * U (g + b + h) * U b) := by
  intro U
  have hA : 0 < U a := regFactor_pos ε a hε ha.le
  have hG : 0 < U g := regFactor_pos ε g hε hg.le
  have hB : 0 < U b := regFactor_pos ε b hε hb.le
  have hH : 0 < U h := regFactor_pos ε h hε hh.le
  have hC : 0 < U c := regFactor_pos ε c hε hc.le
  have h14 : 0 < U (a + g + b) := regFactor_pos ε (a + g + b) hε (by linarith)
  have h25 : 0 < U (g + b + h) := regFactor_pos ε (g + b + h) hε (by linarith)
  have h36 : 0 < U (b + h + c) := regFactor_pos ε (b + h + c) hε (by linarith)
  have h16 : 0 < U (a + g + b + h + c) :=
    regFactor_pos ε (a + g + b + h + c) hε (by linarith)
  refine monogamy_of_bounds (U a) (U g) (U b) (U h) (U c) (U (a + g + b))
      (U (g + b + h)) (U (b + h + c)) (U (a + g + b + h + c))
      hA hG hB hH hC h14 h25 h36 h16 ?_ ?_ ?_ ?_
  · have hs :=
      regFactor_span ε (a + g) b (h + c) hε (by linarith) (by linarith) hb.le
    have hlong : (a + g) + b + (h + c) = a + g + b + h + c := by ring
    have hov : b + (h + c) = b + h + c := by ring
    simpa [hlong, hov] using hs
  · have h1 := regFactor_le ε a (a + g + b) hε ha.le (by linarith)
    have h2 := regFactor_le ε h (g + b + h) hε hh.le (by linarith)
    calc
      U a * U h ≤ U (a + g + b) * U h := mul_le_mul_of_nonneg_right h1 hH.le
      _ ≤ U (a + g + b) * U (g + b + h) := mul_le_mul_of_nonneg_left h2 h14.le
  · have h1 := regFactor_le ε g (g + b + h) hε hg.le (by linarith)
    have h2 := regFactor_le ε c (b + h + c) hε hc.le (by linarith)
    calc
      U c * U g ≤ U c * U (g + b + h) := mul_le_mul_of_nonneg_left h1 hC.le
      _ ≤ U (b + h + c) * U (g + b + h) := mul_le_mul_of_nonneg_right h2 h25.le
      _ = U (g + b + h) * U (b + h + c) := by ring
  · have h1 := regFactor_le ε a (a + g + b) hε ha.le (by linarith)
    have h2 := regFactor_le ε b (g + b + h) hε hb.le (by linarith)
    have h3 := regFactor_le ε c (b + h + c) hε hc.le (by linarith)
    calc
      U a * U b * U c ≤ U (a + g + b) * U b * U c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hB.le) hC.le
      _ ≤ U (a + g + b) * U (g + b + h) * U c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h14.le) hC.le
      _ ≤ U (a + g + b) * U (g + b + h) * U (b + h + c) :=
        mul_le_mul_of_nonneg_left h3 (mul_pos h14 h25).le

/-- The disconnected regulated pairing is shorter exactly when its factor product is. -/
theorem pairing_switch_reg (L ε a b c d : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (hab : 2 * ε < b - a) (hgap : 2 * ε < c - b) (hcd : 2 * ε < d - c) :
    surfaceLength L (b - a) ε + surfaceLength L (d - c) ε ≤
        surfaceLength L (d - a) ε + surfaceLength L (c - b) ε ↔
      regFactor ε (b - a) * regFactor ε (d - c) ≤
        regFactor ε (d - a) * regFactor ε (c - b) := by
  have hda : 2 * ε < d - a := by linarith
  set kap : ℝ := 2 * L
  have hkap : 0 < kap := by positivity
  set delta : ℝ := Real.log (2 * ε)
  have hform (ℓ : ℝ) (hℓ : 2 * ε < ℓ) :
      surfaceLength L ℓ ε = kap * (Real.log (regFactor ε ℓ) - delta) := by
    simpa [kap, delta] using surfaceLength_factor L ℓ ε hε hℓ
  rw [hform (b - a) hab, hform (d - c) hcd, hform (d - a) hda, hform (c - b) hgap]
  have hUa : 0 < regFactor ε (b - a) := regFactor_pos ε (b - a) hε hab.le
  have hUc : 0 < regFactor ε (d - c) := regFactor_pos ε (d - c) hε hcd.le
  have hUda : 0 < regFactor ε (d - a) := regFactor_pos ε (d - a) hε hda.le
  have hUgap : 0 < regFactor ε (c - b) := regFactor_pos ε (c - b) hε hgap.le
  have two (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      kap * (Real.log p - delta) + kap * (Real.log q - delta) =
        kap * (Real.log (p * q) - 2 * delta) := by
    rw [Real.log_mul hp.ne' hq.ne']
    ring
  rw [two _ _ hUa hUc, two _ _ hUda hUgap, mul_le_mul_iff_of_pos_left hkap,
    sub_le_sub_iff_right, Real.log_le_log_iff (mul_pos hUa hUc) (mul_pos hUda hUgap)]

/-- The identity behind the regulated mutual information, with the gap in closed form.
`mutualInfoReg_eq` states the result for `mutualInfoReg`. -/
theorem mutual_information_reg (L ε a b c d : ℝ) (hε : 0 < ε) (hab : 2 * ε < b - a)
    (hgap : 2 * ε < c - b) (hcd : 2 * ε < d - c) :
    let disc := surfaceLength L (b - a) ε + surfaceLength L (d - c) ε
    let conn := surfaceLength L (d - a) ε + surfaceLength L (c - b) ε
    disc - min disc conn = max 0 (disc - conn) ∧
      disc - conn = 2 * L * Real.log (regFactor ε (b - a) * regFactor ε (d - c) /
        (regFactor ε (d - a) * regFactor ε (c - b))) := by
  intro disc conn
  have hda : 2 * ε < d - a := by linarith
  set kap : ℝ := 2 * L
  set delta : ℝ := Real.log (2 * ε)
  have hform (ℓ : ℝ) (hℓ : 2 * ε < ℓ) :
      surfaceLength L ℓ ε = kap * (Real.log (regFactor ε ℓ) - delta) := by
    simpa [kap, delta] using surfaceLength_factor L ℓ ε hε hℓ
  have hUa : 0 < regFactor ε (b - a) := regFactor_pos ε (b - a) hε hab.le
  have hUc : 0 < regFactor ε (d - c) := regFactor_pos ε (d - c) hε hcd.le
  have hUda : 0 < regFactor ε (d - a) := regFactor_pos ε (d - a) hε hda.le
  have hUgap : 0 < regFactor ε (c - b) := regFactor_pos ε (c - b) hε hgap.le
  have hdisc : disc = kap * (Real.log (regFactor ε (b - a) * regFactor ε (d - c)) -
      2 * delta) := by
    simp only [disc, hform (b - a) hab, hform (d - c) hcd]
    rw [Real.log_mul hUa.ne' hUc.ne']
    ring
  have hconn : conn = kap * (Real.log (regFactor ε (d - a) * regFactor ε (c - b)) -
      2 * delta) := by
    simp only [conn, hform (d - a) hda, hform (c - b) hgap]
    rw [Real.log_mul hUda.ne' hUgap.ne']
    ring
  refine ⟨sub_min_eq_max disc conn, ?_⟩
  rw [hdisc, hconn, ← mul_sub]
  have hcancel :
      Real.log (regFactor ε (b - a) * regFactor ε (d - c)) - 2 * delta -
          (Real.log (regFactor ε (d - a) * regFactor ε (c - b)) - 2 * delta) =
        Real.log (regFactor ε (b - a) * regFactor ε (d - c)) -
          Real.log (regFactor ε (d - a) * regFactor ε (c - b)) := by
    ring
  rw [hcancel, ← Real.log_div (mul_pos hUa hUc).ne' (mul_pos hUda hUgap).ne']

/-- The mutual information of two disjoint intervals for the regulated arc length, as
lengths: the two single arcs minus the shorter noncrossing pairing. Dividing by `4G`
gives the entropy. -/
noncomputable def mutualInfoReg (L ε a b c d : ℝ) : ℝ :=
  surfaceLength L (b - a) ε + surfaceLength L (d - c) ε -
    min (surfaceLength L (b - a) ε + surfaceLength L (d - c) ε)
      (surfaceLength L (d - a) ε + surfaceLength L (c - b) ε)

/-- The regulated mutual information is `2L` times the positive part of the logarithm of
the ratio of `regFactor` products. -/
theorem mutualInfoReg_eq (L ε a b c d : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) (hab : 2 * ε < b - a)
    (hgap : 2 * ε < c - b) (hcd : 2 * ε < d - c) :
    mutualInfoReg L ε a b c d = 2 * L * max 0 (Real.log (regFactor ε (b - a) *
      regFactor ε (d - c) / (regFactor ε (d - a) * regFactor ε (c - b)))) := by
  obtain ⟨h1, h2⟩ := mutual_information_reg L ε a b c d hε hab hgap hcd
  rw [mutualInfoReg, h1, h2, mul_max_of_nonneg _ _ (by positivity), mul_zero]

/-- Monogamy for three disjoint intervals, using the regulated arc length. -/
theorem three_region_monogamy_reg (L ε x1 x2 x3 x4 x5 x6 : ℝ) (hL : 0 ≤ L) (hε : 0 < ε)
    (h12 : 2 * ε < x2 - x1) (h23 : 2 * ε < x3 - x2) (h34 : 2 * ε < x4 - x3)
    (h45 : 2 * ε < x5 - x4) (h56 : 2 * ε < x6 - x5) :
    let chord (u v : ℝ) := surfaceLength L (v - u) ε
    let sA := chord x1 x2
    let sB := chord x3 x4
    let sC := chord x5 x6
    let sAB := min (sA + sB) (chord x1 x4 + chord x2 x3)
    let sBC := min (sB + sC) (chord x3 x6 + chord x4 x5)
    let sAC := min (sA + sC) (chord x1 x6 + chord x2 x5)
    let sABC := min (min (min (min (sA + sB + sC) (chord x1 x4 + chord x2 x3 + sC))
        (sA + chord x3 x6 + chord x4 x5)) (chord x1 x6 + chord x2 x3 + chord x4 x5))
        (chord x1 x6 + chord x2 x5 + sB)
    sAB + sAC + sBC ≥ sA + sB + sC + sABC := by
  intro chord sA sB sC sAB sBC sAC sABC
  set a : ℝ := x2 - x1
  set g : ℝ := x3 - x2
  set b : ℝ := x4 - x3
  set h : ℝ := x5 - x4
  set c : ℝ := x6 - x5
  have ha : 2 * ε < a := h12
  have hg : 2 * ε < g := h23
  have hb : 2 * ε < b := h34
  have hh : 2 * ε < h := h45
  have hc : 2 * ε < c := h56
  set ℓ14 : ℝ := a + g + b
  set ℓ25 : ℝ := g + b + h
  set ℓ36 : ℝ := b + h + c
  set ℓ16 : ℝ := a + g + b + h + c
  have h14 : 2 * ε < ℓ14 := by linarith
  have h25 : 2 * ε < ℓ25 := by linarith
  have h36 : 2 * ε < ℓ36 := by linarith
  have h16 : 2 * ε < ℓ16 := by linarith
  have h14x : ℓ14 = x4 - x1 := by simp only [ℓ14, a, g, b]; ring
  have h25x : ℓ25 = x5 - x2 := by simp only [ℓ25, g, b, h]; ring
  have h36x : ℓ36 = x6 - x3 := by simp only [ℓ36, b, h, c]; ring
  have h16x : ℓ16 = x6 - x1 := by simp only [ℓ16, a, g, b, h, c]; ring
  set kap : ℝ := 2 * L
  have hkap : 0 ≤ kap := by linarith
  set delta : ℝ := Real.log (2 * ε)
  have same (u v p : ℝ) (hp : p = v - u) (h0 : 2 * ε < p) :
      chord u v = kap * (Real.log (regFactor ε p) - delta) := by
    have hv : v - u = p := hp.symm
    simpa [chord, kap, delta, hv] using surfaceLength_factor L p ε hε h0
  have cA : sA = kap * (Real.log (regFactor ε a) - delta) := same x1 x2 a rfl ha
  have cB : sB = kap * (Real.log (regFactor ε b) - delta) := same x3 x4 b rfl hb
  have cC : sC = kap * (Real.log (regFactor ε c) - delta) := same x5 x6 c rfl hc
  have cG : chord x2 x3 = kap * (Real.log (regFactor ε g) - delta) :=
    same x2 x3 g rfl hg
  have cH : chord x4 x5 = kap * (Real.log (regFactor ε h) - delta) :=
    same x4 x5 h rfl hh
  have c14 : chord x1 x4 = kap * (Real.log (regFactor ε ℓ14) - delta) := by
    simpa [h14x] using same x1 x4 ℓ14 h14x h14
  have c25 : chord x2 x5 = kap * (Real.log (regFactor ε ℓ25) - delta) := by
    simpa [h25x] using same x2 x5 ℓ25 h25x h25
  have c36 : chord x3 x6 = kap * (Real.log (regFactor ε ℓ36) - delta) := by
    simpa [h36x] using same x3 x6 ℓ36 h36x h36
  have c16 : chord x1 x6 = kap * (Real.log (regFactor ε ℓ16) - delta) := by
    simpa [h16x] using same x1 x6 ℓ16 h16x h16
  set Ua := regFactor ε a
  set Ug := regFactor ε g
  set Ub := regFactor ε b
  set Uh := regFactor ε h
  set Uc := regFactor ε c
  set U14 := regFactor ε ℓ14
  set U25 := regFactor ε ℓ25
  set U36 := regFactor ε ℓ36
  set U16 := regFactor ε ℓ16
  have hUa : 0 < Ua := regFactor_pos ε a hε ha.le
  have hUg : 0 < Ug := regFactor_pos ε g hε hg.le
  have hUb : 0 < Ub := regFactor_pos ε b hε hb.le
  have hUh : 0 < Uh := regFactor_pos ε h hε hh.le
  have hUc : 0 < Uc := regFactor_pos ε c hε hc.le
  have hU14 : 0 < U14 := regFactor_pos ε ℓ14 hε h14.le
  have hU25 : 0 < U25 := regFactor_pos ε ℓ25 hε h25.le
  have hU36 : 0 < U36 := regFactor_pos ε ℓ36 hε h36.le
  have hU16 : 0 < U16 := regFactor_pos ε ℓ16 hε h16.le
  have two (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      kap * (Real.log p - delta) + kap * (Real.log q - delta) =
        kap * (Real.log (p * q) - 2 * delta) := by
    rw [Real.log_mul hp.ne' hq.ne']
    ring
  have three (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
      kap * (Real.log p - delta) + kap * (Real.log q - delta) +
          kap * (Real.log r - delta) =
        kap * (Real.log (p * q * r) - 3 * delta) := by
    rw [Real.log_mul (mul_pos hp hq).ne' hr.ne', Real.log_mul hp.ne' hq.ne']
    ring
  have logMin (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      min (Real.log p) (Real.log q) = Real.log (min p q) := by
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq, min_eq_left ((Real.log_le_log_iff hp hq).2 hpq)]
    · rw [min_eq_right hpq, min_eq_right ((Real.log_le_log_iff hq hp).2 hpq)]
  have mulMin (x y : ℝ) : min (kap * x) (kap * y) = kap * min x y := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, min_eq_left (mul_le_mul_of_nonneg_left hxy hkap)]
    · rw [min_eq_right hxy, min_eq_right (mul_le_mul_of_nonneg_left hxy hkap)]
  have pack3 (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      min (kap * (Real.log p - 3 * delta)) (kap * (Real.log q - 3 * delta)) =
        kap * (Real.log (min p q) - 3 * delta) := by
    rw [mulMin, min_sub_sub_right, logMin p q hp hq]
  set pAB : ℝ := min (Ua * Ub) (U14 * Ug)
  set pAC : ℝ := min (Ua * Uc) (U16 * U25)
  set pBC : ℝ := min (Ub * Uc) (U36 * Uh)
  set p1 : ℝ := Ua * Ub * Uc
  set p2 : ℝ := U14 * Ug * Uc
  set p3 : ℝ := Ua * U36 * Uh
  set p4 : ℝ := U16 * Ug * Uh
  set p5 : ℝ := U16 * U25 * Ub
  set pABC : ℝ := min (min (min (min p1 p2) p3) p4) p5
  have hAB0 : 0 < pAB := lt_min (mul_pos hUa hUb) (mul_pos hU14 hUg)
  have hAC0 : 0 < pAC := lt_min (mul_pos hUa hUc) (mul_pos hU16 hU25)
  have hBC0 : 0 < pBC := lt_min (mul_pos hUb hUc) (mul_pos hU36 hUh)
  have h10 : 0 < p1 := mul_pos (mul_pos hUa hUb) hUc
  have h20 : 0 < p2 := mul_pos (mul_pos hU14 hUg) hUc
  have h30 : 0 < p3 := mul_pos (mul_pos hUa hU36) hUh
  have h40 : 0 < p4 := mul_pos (mul_pos hU16 hUg) hUh
  have h50 : 0 < p5 := mul_pos (mul_pos hU16 hU25) hUb
  have hAB : sAB = kap * (Real.log pAB - 2 * delta) := by
    simp only [sAB, pAB, cA, cB, c14, cG, Ua, Ub, U14, Ug]
    rw [two (regFactor ε a) (regFactor ε b) hUa hUb,
      two (regFactor ε ℓ14) (regFactor ε g) hU14 hUg, mulMin, min_sub_sub_right,
      logMin (regFactor ε a * regFactor ε b) (regFactor ε ℓ14 * regFactor ε g)
        (mul_pos hUa hUb) (mul_pos hU14 hUg)]
  have hAC : sAC = kap * (Real.log pAC - 2 * delta) := by
    simp only [sAC, pAC, cA, cC, c16, c25, Ua, Uc, U16, U25]
    rw [two (regFactor ε a) (regFactor ε c) hUa hUc,
      two (regFactor ε ℓ16) (regFactor ε ℓ25) hU16 hU25, mulMin, min_sub_sub_right,
      logMin (regFactor ε a * regFactor ε c) (regFactor ε ℓ16 * regFactor ε ℓ25)
        (mul_pos hUa hUc) (mul_pos hU16 hU25)]
  have hBC : sBC = kap * (Real.log pBC - 2 * delta) := by
    simp only [sBC, pBC, cB, cC, c36, cH, Ub, Uc, U36, Uh]
    rw [two (regFactor ε b) (regFactor ε c) hUb hUc,
      two (regFactor ε ℓ36) (regFactor ε h) hU36 hUh, mulMin, min_sub_sub_right,
      logMin (regFactor ε b * regFactor ε c) (regFactor ε ℓ36 * regFactor ε h)
        (mul_pos hUb hUc) (mul_pos hU36 hUh)]
  have e1 : sA + sB + sC = kap * (Real.log p1 - 3 * delta) := by
    simp only [p1, cA, cB, cC, Ua, Ub, Uc]
    exact three (regFactor ε a) (regFactor ε b) (regFactor ε c) hUa hUb hUc
  have e2 : chord x1 x4 + chord x2 x3 + sC = kap * (Real.log p2 - 3 * delta) := by
    simp only [p2, c14, cG, cC, U14, Ug, Uc]
    exact three (regFactor ε ℓ14) (regFactor ε g) (regFactor ε c) hU14 hUg hUc
  have e3 : sA + chord x3 x6 + chord x4 x5 = kap * (Real.log p3 - 3 * delta) := by
    simp only [p3, cA, c36, cH, Ua, U36, Uh]
    exact three (regFactor ε a) (regFactor ε ℓ36) (regFactor ε h) hUa hU36 hUh
  have e4 : chord x1 x6 + chord x2 x3 + chord x4 x5 =
      kap * (Real.log p4 - 3 * delta) := by
    simp only [p4, c16, cG, cH, U16, Ug, Uh]
    exact three (regFactor ε ℓ16) (regFactor ε g) (regFactor ε h) hU16 hUg hUh
  have e5 : chord x1 x6 + chord x2 x5 + sB = kap * (Real.log p5 - 3 * delta) := by
    simp only [p5, c16, c25, cB, U16, U25, Ub]
    exact three (regFactor ε ℓ16) (regFactor ε ℓ25) (regFactor ε b) hU16 hU25 hUb
  have hABC : sABC = kap * (Real.log pABC - 3 * delta) := by
    simp only [sABC, pABC, e1, e2, e3, e4, e5]
    have h12 : 0 < min p1 p2 := lt_min h10 h20
    have h123 : 0 < min (min p1 p2) p3 := lt_min h12 h30
    have h1234 : 0 < min (min (min p1 p2) p3) p4 := lt_min h123 h40
    rw [pack3 p1 p2 h10 h20, pack3 (min p1 p2) p3 h12 h30,
      pack3 (min (min p1 p2) p3) p4 h123 h40,
      pack3 (min (min (min p1 p2) p3) p4) p5 h1234 h50]
  rw [hAB, hAC, hBC, e1, hABC]
  have gatherL :
      kap * (Real.log pAB - 2 * delta) + kap * (Real.log pAC - 2 * delta) +
          kap * (Real.log pBC - 2 * delta) =
        kap * (Real.log (pAB * pAC * pBC) - 6 * delta) := by
    rw [Real.log_mul (mul_pos hAB0 hAC0).ne' hBC0.ne', Real.log_mul hAB0.ne' hAC0.ne']
    ring
  have hpABC : 0 < pABC := by
    simp only [pABC]
    exact lt_min (lt_min (lt_min (lt_min h10 h20) h30) h40) h50
  have gatherR :
      kap * (Real.log p1 - 3 * delta) + kap * (Real.log pABC - 3 * delta) =
        kap * (Real.log (p1 * pABC) - 6 * delta) := by
    rw [Real.log_mul h10.ne' hpABC.ne']
    ring
  rw [gatherL, gatherR]
  refine mul_le_mul_of_nonneg_left ?_ hkap
  refine sub_le_sub_right (Real.log_le_log (mul_pos h10 hpABC) ?_) _
  simpa [pAB, pAC, pBC, p1, pABC, Ua, Ug, Ub, Uh, Uc, U14, U25, U36, U16] using
    monogamy_products_reg ε a g b h c hε ha hg hb hh hc

/-- In the nonrotating case the two chiral contributions to the Cardy formula are equal. -/
theorem btz_entropy_eq_cardy (L G M : ℝ) (hL : 0 < L) (hG : 0 < G) :
    2 * π * (L * Real.sqrt (8 * G * M)) / (4 * G)
      = 2 * (2 * π * Real.sqrt (brownHenneaux L G * (M * L / 2) / 6)) := by
  have h1 : (8 : ℝ) * G * M = (8 * G) ^ 2 * (M / (8 * G)) := by
    field_simp
  have h2 : brownHenneaux L G * (M * L / 2) / 6 = L ^ 2 * (M / (8 * G)) := by
    unfold brownHenneaux
    field_simp
    ring
  rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  field_simp
  ring

end FromAxioms.Holography
