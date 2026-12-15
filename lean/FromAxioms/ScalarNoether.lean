import FromAxioms.FieldCharge

/-!
# Internal rotations of a complex scalar field

The potential can be any smooth function of the squared modulus.
The diagonal coefficients allow a Lorentzian kinetic term. The rotation
current is computed directly from the derivative of the kinetic density.
-/
namespace FromAxioms.ScalarNoether

open Complex FieldAction FieldEuler FieldNoether FieldCharge
open scoped ContDiff InnerProductSpace
noncomputable section

variable {n : ℕ} (c : Fin n → ℝ) (W : ℝ → ℝ)

def density (z : Jet n ℂ) :=
  (∑ i, c i / 2 * ‖z.2 i‖^2) - W (‖z.1‖^2)

theorem smooth (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (density c W) := by
  unfold density
  apply ContDiff.sub
  · apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (((contDiff_apply ℝ ℂ i).comp contDiff_snd).norm_sq ℂ)
  · exact hW.comp (contDiff_fst.norm_sq ℂ)

def generator := I • ContinuousLinearMap.id ℝ ℂ

def phase : Symmetry (density c W) generator where
  R t := exp (↑t * I) • ContinuousLinearMap.id ℝ ℂ
  start := by simp
  velocity := by
    have d := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const I).cexp).smul_const
      (ContinuousLinearMap.id ℝ ℂ)
    simpa [generator] using d
  preserves t z := by
    have e (v : ℂ) : ‖(exp (↑t * I) • ContinuousLinearMap.id ℝ ℂ) v‖ = ‖v‖ := by
      change ‖exp (↑t * I) * v‖ = _
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simp only [density, act, e]

theorem kinetic (hW : ContDiff ℝ ∞ W) (z : Jet n ℂ) (i : Fin n) (v : ℂ) :
    fderiv ℝ (density c W) z (slot i v) = c i * ⟪z.2 i,v⟫_ℝ := by
  let d : Fin n → ℂ := Pi.single i v
  have dz : HasDerivAt (fun t : ℝ => z + t • slot i v) (slot i v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (slot i v)).const_add z
  have h := (((smooth c W hW).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 dz
  simp only [zero_smul,add_zero] at h
  have dk (j : Fin n) : HasDerivAt (fun t : ℝ => c j / 2 * ‖z.2 j + t • d j‖ ^ 2)
      (c j * ⟪z.2 j,d j⟫_ℝ) 0 := by
    have e := (((hasDerivAt_id' (0:ℝ)).smul_const (d j)).const_add (z.2 j)).norm_sq
    apply (e.const_mul (c j / 2)).congr_deriv
    simp
    ring
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => dk j)).sub_const (W (‖z.1‖^2))
  have he : density c W ∘ (fun t : ℝ => z + t • slot i v) =
      fun t : ℝ => (∑ j, c j / 2 * ‖z.2 j + t • d j‖ ^ 2) - W (‖z.1‖^2) := by
    funext t
    simp [density,slot,d]
  rw [he] at h
  rw [h.unique hd, Finset.sum_eq_single i]
  · simp [d]
  · intro j _ hj
    simp [d, Pi.single_eq_of_ne hj]
  · simp

def current (u : X n → ℂ) : Current n :=
  fun i x => c i * ⟪fderiv ℝ u x (axis i), I * u x⟫_ℝ

theorem current_eq (hW : ContDiff ℝ ∞ W) (u : X n → ℂ) :
    internal (density c W) u generator = current c u := by
  funext i x
  exact kinetic c W hW (jet u x) i (I * u x)

theorem balance {m : ℕ} (k : Fin (m+1) → ℝ) (hW : ContDiff ℝ ∞ W)
    {u : X (m+1) → ℂ} (hu : ContDiff ℝ ∞ u) (s : Stationary (density k W) u)
    {a b : X (m+1)} (hle : a ≤ b) : Balanced (current k u) a b := by
  rw [← current_eq k W hW]
  exact rotations a b (smooth k W hW) hu hle s (phase k W)

end
end FromAxioms.ScalarNoether
