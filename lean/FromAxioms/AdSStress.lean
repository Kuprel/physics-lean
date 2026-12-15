import FromAxioms.AdSBoundary

/-!
# Stress tensor reconstruction

On the 1+1 dimensional boundary use independent smooth coordinates (t,x).
An arbitrary symmetric, traceless and conserved stress tensor gives a unique
gauge-fixed Einstein metric in the class studied in `AdSBoundary`. Its stress
is read off from the subleading metric at the conformal boundary.

Here the stress is defined as those subleading coefficients: T_tt = T_xx = P and
T_tx = Q. That the Brown-York stress of the cutoff surface, with the counterterm of
Balasubramanian and Kraus (hep-th/9902121), is a fixed constant multiple of this tensor
in the limit is cited, not proved. `AdSSymmetry.btz_scale` fixes the factor from the BTZ energies.
-/

namespace FromAxioms.AdSStress

open FromAxioms.Curvature FromAxioms.AdSGravity FromAxioms.AdSBoundary
open FromAxioms.BTZ (radius reciprocal)
open Filter Topology Real Matrix
open scoped ContDiff

noncomputable section

abbrev Plane := Fin 2 → ℝ
abbrev Scalar := ↥(SmoothFn 2)
abbrev Tensor := Matrix (Fin 2) (Fin 2) Scalar
abbrev d := smoothD 2

/-- The flat-space Ward identities in coordinates with metric diag(-1,1). -/
def Ward (T : Tensor) : Prop :=
  Tᵀ = T ∧ -T 0 0 + T 1 1 = 0 ∧ ∀ i, -d 0 (T 0 i) + d 1 (T 1 i) = 0

abbrev Stresses := {T : Tensor // Ward T}

def project (p : Point) : Plane := ![p 0, p 2]
def embed (x : Plane) : Point := ![x 0, 0, x 1]

def lift (f : Scalar) : Field :=
  ⟨(f : Plane → ℝ) ∘ project, (smooth_contDiff f).comp (by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [project] <;> fun_prop)⟩

def slice (f : Field) : Scalar :=
  ⟨(f : Point → ℝ) ∘ embed, (smooth_contDiff f).comp (by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [embed] <;> fun_prop)⟩

theorem slice_lift (f : Scalar) : slice (lift f) = f := by
  apply Subtype.ext
  funext x
  change (f : Plane → ℝ) (project (embed x)) = _
  rw [show project (embed x) = x by ext i; fin_cases i <;> rfl]

theorem lift_slice {f : Field} (hf : D 1 f = 0) : lift (slice f) = f := by
  apply field_ext
  intro t q x
  exact radial_constant hf t x 0 q

theorem lift_injective : Function.Injective lift :=
  Function.LeftInverse.injective slice_lift

theorem lift_radial (f : Scalar) : D 1 (lift f) = 0 := by
  apply field_ext
  intro t q x
  have hl : HasDerivAt (fun z : ℝ => ![t, z, x]) (Pi.single 1 (1 : ℝ)) q := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have hd := (smooth_differentiable (lift f) ![t, q, x]).hasFDerivAt.comp_hasDerivAt q hl
  exact hd.unique (hasDerivAt_const _ ((f : Plane → ℝ) ![t, x]))

theorem lift_derivative (f : Scalar) (i : Fin 2) :
    D (if i = 0 then 0 else 2) (lift f) = lift (d i f) := by
  apply Subtype.ext
  funext p
  let c := if i = 0 then (0 : Fin 3) else 2
  let γ (z : ℝ) := p + z • Pi.single c (1 : ℝ)
  have hγ : HasDerivAt γ (Pi.single c (1 : ℝ)) 0 := by
    simpa only [one_smul, γ] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single c (1 : ℝ))).const_add p
  have hp : HasDerivAt (project ∘ γ) (Pi.single i (1 : ℝ)) 0 := by
    rw [hasDerivAt_pi]
    intro j
    fin_cases i <;> fin_cases j <;> simp [project, γ, c] <;>
      first | exact hasDerivAt_const _ _ | exact (hasDerivAt_id' _).const_add _
  have hf := (smooth_differentiable f (project (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hp
  have h := ((smooth_differentiable (lift f) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).unique hf
  rw [show γ 0 = p by simp [γ]] at h
  exact h

theorem lift_time (f : Scalar) : D 0 (lift f) = lift (d 0 f) :=
  lift_derivative f 0

theorem lift_space (f : Scalar) : D 2 (lift f) = lift (d 1 f) :=
  lift_derivative f 1

def flat (p q : Scalar) : Tensor := !![p, q; q, p]

theorem ward_flat (p q : Scalar) :
    Ward (flat p q) ↔ d 0 p = d 1 q ∧ d 0 q = d 1 p := by
  have hs : (flat p q)ᵀ = flat p q := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Ward, and_iff_right hs]
  simp [flat, Fin.forall_fin_two, neg_add_eq_zero]

theorem ward_form {T : Tensor} (h : Ward T) : flat (T 0 0) (T 0 1) = T := by
  have hs : T 1 0 = T 0 1 := congrArg (fun M : Tensor => M 0 1) h.1
  have hd : T 0 0 = T 1 1 := neg_add_eq_zero.mp h.2.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flat, hs, hd]

/-- Reconstruct the two metric coefficients by extending the first row of the stress. -/
def data (T : Tensor) : Field × Field := (lift (T 0 0), lift (T 0 1))
def stress (s : Field × Field) : Tensor := flat (slice s.1) (slice s.2)

theorem solution_of_ward {L : ℝ} (hL : L ≠ 0) {T : Tensor} (h : Ward T) :
    Solution L (data T).1 (data T).2 := by
  have hc := (ward_flat (T 0 0) (T 0 1)).mp (by rw [ward_form h]; exact h)
  rw [field_equations hL]
  refine ⟨lift_radial _, lift_radial _, ?_⟩
  simp only [Conserved, data, lift_time, lift_space, hc.1, hc.2, and_self]

theorem ward_of_solution {L : ℝ} (hL : L ≠ 0) (s : Solutions L) : Ward (stress s.val) := by
  obtain ⟨hp, hq, ht, hx⟩ := (field_equations hL _ _).mp s.property
  rw [stress, ward_flat]
  constructor
  · apply lift_injective
    rw [← lift_time, ← lift_space, lift_slice hp, lift_slice hq, ht]
  · apply lift_injective
    rw [← lift_time, ← lift_space, lift_slice hp, lift_slice hq, hx]

theorem data_stress {L : ℝ} (hL : L ≠ 0) (s : Solutions L) : data (stress s.val) = s.val := by
  obtain ⟨hp, hq, _⟩ := (field_equations hL _ _).mp s.property
  change (lift (slice s.val.1), lift (slice s.val.2)) = _
  rw [lift_slice hp, lift_slice hq]

theorem stress_data (T : Stresses) : stress (data T.val) = T.val := by
  rw [stress, data]
  simp only [slice_lift]
  exact ward_form T.property

/-- The two sides use different domains. The boundary equations involve no bulk variables. -/
def stressEquiv {L : ℝ} (hL : L ≠ 0) : Solutions L ≃ Stresses where
  toFun s := ⟨stress s.val, ward_of_solution hL s⟩
  invFun T := ⟨data T.val, solution_of_ward hL T.property⟩
  left_inv s := Subtype.ext (data_stress hL s)
  right_inv T := Subtype.ext (stress_data T)

/-! ## Reading a stress from the metric itself -/

/-- Subtract the universal leading term and remove the metric's scale. -/
def coefficients (L : ℝ) (g : Mat Field) : Field × Field :=
  ((1 / 4 : ℝ) • ((L ^ 2)⁻¹ • g 0 0 + radius ^ 2),
   (1 / 2 : ℝ) • ((L ^ 2)⁻¹ • g 0 2))

theorem coefficients_bulk {L : ℝ} (hL : L ≠ 0) (P Q : Field) :
    coefficients L (bulk radius P Q L) = (P, Q) := by
  have h4 : (4 : Field) * P = (4 : ℝ) • P := by
    rw [Algebra.smul_def, map_ofNat]
  have h2 : (2 : Field) * Q = (2 : ℝ) • Q := by rw [two_mul, two_smul]
  simp only [coefficients, bulk, Matrix.smul_apply, inv_smul_smul₀ (pow_ne_zero 2 hL)]
  change ((1 / 4 : ℝ) • (4 * P - 1 * radius ^ 2 + radius ^ 2),
    (1 / 2 : ℝ) • -(-(2 * Q))) = _
  rw [one_mul, sub_add_cancel, neg_neg, h4, h2, smul_smul, smul_smul]
  norm_num

def Admissible (L : ℝ) (g : Mat Field) : Prop :=
  ∃ s : Solutions L, g = bulk radius s.val.1 s.val.2 L

/-- Compare the finite metric coefficients at fixed t,x with the first row of the stress.
For a symmetric traceless tensor those two entries determine the whole tensor. -/
def HasStress (L : ℝ) (g : Mat Field) (T : Tensor) : Prop :=
  Ward T ∧ ∀ t x : ℝ,
    Tendsto (fun q => value (coefficients L g).1 ![t, q, x]) atTop
      (𝓝 ((T 0 0 : Plane → ℝ) ![t, x])) ∧
    Tendsto (fun q => value (coefficients L g).2 ![t, q, x]) atTop
      (𝓝 ((T 0 1 : Plane → ℝ) ![t, x]))

theorem has_stress_iff {L : ℝ} (hL : L ≠ 0) (s : Solutions L) (T : Tensor) :
    HasStress L (bulk radius s.val.1 s.val.2 L) T ↔ stress s.val = T := by
  obtain ⟨hp, hq, _⟩ := (field_equations hL _ _).mp s.property
  simp only [HasStress, coefficients_bulk hL]
  constructor
  · rintro ⟨hw, ht⟩
    have h1 : s.val.1 = lift (T 0 0) := by
      apply field_ext
      intro t q x
      have h := (ht t x).1
      simp_rw [fun a => radial_constant hp t x a q] at h
      exact tendsto_nhds_unique tendsto_const_nhds h
    have h2 : s.val.2 = lift (T 0 1) := by
      apply field_ext
      intro t q x
      have h := (ht t x).2
      simp_rw [fun a => radial_constant hq t x a q] at h
      exact tendsto_nhds_unique tendsto_const_nhds h
    rw [stress, h1, h2, slice_lift, slice_lift, ward_form hw]
  · rintro rfl
    refine ⟨ward_of_solution hL s, fun t x => ?_⟩
    simp_rw [fun q => radial_constant hp t x q 0, fun q => radial_constant hq t x q 0]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Existence and uniqueness for the metric, stated with limits at infinity as the data. -/
theorem unique_metric {L : ℝ} (hL : L ≠ 0) {T : Tensor} (h : Ward T) :
    ∃! g, Admissible L g ∧ HasStress L g T := by
  let s := (stressEquiv hL).symm ⟨T, h⟩
  have hs : stress s.val = T := stress_data ⟨T, h⟩
  refine ⟨bulk radius s.val.1 s.val.2 L, ⟨⟨s, rfl⟩, (has_stress_iff hL s T).mpr hs⟩, ?_⟩
  rintro g ⟨⟨v, rfl⟩, hv⟩
  have he : v = s := (stressEquiv hL).injective
    (Subtype.ext (((has_stress_iff hL v T).mp hv).trans hs.symm))
  rw [he]

theorem unique_stress {L : ℝ} (hL : L ≠ 0) {g : Mat Field} (hg : Admissible L g) :
    ∃! T, HasStress L g T := by
  obtain ⟨s, rfl⟩ := hg
  exact ⟨stress s.val, (has_stress_iff hL s _).mpr rfl,
    fun T h => ((has_stress_iff hL s T).mp h).symm⟩

end

end FromAxioms.AdSStress
