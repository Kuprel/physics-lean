import FromAxioms.KruskalChart
import FromAxioms.Schwarzschild

/-!
# Schwarzschild in global null coordinates

The sphere carries its usual unit round metric. In the line element
`w` is the squared angular speed. The change from the ingoing metric
is checked on every tangent vector. Exchanging U,V supplies the other
chart. The coefficients remain smooth at the bifurcation sphere itself.
-/

namespace FromAxioms.KruskalMetric
noncomputable section
open Real Set KruskalRadius KruskalChart
open scoped ContDiff

def factor (R : ℝ) (z : Plane) := 4 * R^2 / (scale z * exp (scale z))
def line (R : ℝ) (z X : Plane) (w : ℝ) :=
  -(factor R z) * X.1 * X.2 + (radius R z)^2 * w

variable {z : Plane} {R : ℝ}

theorem coefficients (hR : 0 < R) (hz : z ∈ region) :
    ContDiffAt ℝ ∞ (factor R) z ∧ ContDiffAt ℝ ∞ (fun p => radius R p ^ 2) z ∧
    0 < factor R z ∧ 0 < radius R z := by
  have hx := positive hz
  have hc := regular hz
  exact ⟨contDiffAt_const.div (hc.mul hc.exp) (mul_pos hx (exp_pos _)).ne',
    (contDiffAt_const.mul hc).pow 2, by unfold factor; positivity, mul_pos hR hx⟩

theorem at_crossing (R : ℝ) (h : z.1 = 0 ∨ z.2 = 0) :
    factor R z = 4 * R^2 / exp 1 ∧ radius R z = R := by
  have hz : scale z = 1 := by
    rw [scale, argument, mul_eq_zero.mpr h, neg_zero, ← at_one, left one_pos]
  simp [factor, radius, hz]

/-- One negative square in the time direction and three positive spatial
squares (two are in the tangent plane to the sphere). -/
theorem diagonal (R : ℝ) (z : Plane) (T X w : ℝ) :
    line R z (T-X,T+X) w = factor R z * (-T^2 + X^2) + (radius R z)^2 * w := by
  simp only [line]
  ring

theorem swap (R : ℝ) (z X : Plane) (w : ℝ) :
    line R z.swap X.swap w = line R z X w := by
  have he : scale z.swap = scale z := by simp [scale, argument, mul_comm]
  simp only [line, factor, radius, he, Prod.fst_swap, Prod.snd_swap]
  ring

theorem lapse (hR : 0 < R) (hz : z ∈ region) :
    Schwarzschild.lapse (R / 2) (radius R z)⁻¹ =
      -(z.1 * z.2) / (scale z * exp (scale z)) := by
  have hx := positive hz
  rw [Schwarzschild.lapse, radius, ← equation hz]
  field_simp

/-- Equality of quadratic forms pulled back by `KruskalChart.tangent`.
The azimuth and polar angle are unchanged. -/
theorem isometry (hR : 0 < R) (hz : z ∈ region) (hv : z.2 ≠ 0)
    (X : Plane) (s θ φ : ℝ) :
    Schwarzschild.form (R / 2) (radius R z) s
      ![(velocity R z X).1, (velocity R z X).2, θ, φ]
      ![(velocity R z X).1, (velocity R z X).2, θ, φ] =
    line R z X (θ^2 + s^2 * φ^2) := by
  rw [Schwarzschild.form_eq, lapse hR hz]
  have hx := positive hz
  simp [velocity, line, factor]
  field_simp
  ring

/-- The quadratic inequality and time orientation force both null
coordinates to be nondecreasing, even for nonradial motion. -/
def Future (R : ℝ) (z X : Plane) (w : ℝ) : Prop :=
  0 ≤ X.1 + X.2 ∧ line R z X w ≤ 0

theorem cone (hR : 0 < R) (hz : z ∈ region) {X : Plane} {w : ℝ}
    (hw : 0 ≤ w) (h : Future R z X w) : 0 ≤ X.1 ∧ 0 ≤ X.2 := by
  obtain ⟨ht,hq⟩ := h
  have hf := (coefficients hR hz).2.2.1
  have hp : 0 ≤ X.1 * X.2 := by
    apply nonneg_of_mul_nonneg_right _ hf
    unfold line at hq
    nlinarith [mul_nonneg (sq_nonneg (radius R z)) hw]
  constructor
  · by_contra! hn
    exact (mul_neg_of_neg_of_pos hn (by linarith : 0 < X.2)).not_ge hp
  · by_contra! hn
    exact (mul_neg_of_pos_of_neg (by linarith : 0 < X.1) hn).not_ge hp

theorem radial (hR : 0 < R) (hz : z ∈ region) (X : Plane) :
    Future R z X 0 ↔ 0 ≤ X.1 ∧ 0 ≤ X.2 := by
  refine ⟨cone hR hz le_rfl, fun ⟨hu,hv⟩ => ⟨add_nonneg hu hv, ?_⟩⟩
  have hf := (coefficients hR hz).2.2.1
  simp only [line, mul_zero, add_zero, neg_mul, neg_nonpos]
  exact mul_nonneg (mul_nonneg hf.le hu) hv

end
end FromAxioms.KruskalMetric
