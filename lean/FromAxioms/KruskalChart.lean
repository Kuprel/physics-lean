import FromAxioms.KruskalRadius

/-!
# The two advanced charts of the Kruskal plane

Allow V of either sign. On each half the coordinates (v,r) are a
smooth bijection with all real advanced times and positive radii.
The origins of advanced time are chosen to absorb an additive constant.
-/
namespace FromAxioms.KruskalChart
noncomputable section
open Real Set KruskalRadius
open scoped ContDiff

def advanced (R : ℝ) (z : Plane) : Plane := (2 * R * log z.2, radius R z)

def fromAdvanced (R σ : ℝ) (p : Plane) : Plane :=
  let V := σ * exp (p.1 / (2 * R))
  (-relation (p.2 / R) / V, V)

variable {R σ : ℝ} {z p : Plane}

theorem advance_smooth (hz : z ∈ region) (hv : z.2 ≠ 0) (R : ℝ) :
    ContDiffAt ℝ ∞ (advanced R) z :=
  (contDiffAt_const.mul (contDiffAt_snd.log hv)).prodMk (contDiffAt_const.mul (regular hz))

theorem from_smooth (R : ℝ) (hs : |σ| = 1) : ContDiff ℝ ∞ (fromAdvanced R σ) := by
  have hσ : σ ≠ 0 := by intro h; simp [h] at hs
  unfold fromAdvanced relation
  dsimp
  fun_prop (disch := intro x; exact mul_ne_zero hσ (exp_pos _).ne')

theorem cover (hR : 0 < R) (hs : |σ| = 1) (hp : 0 < p.2) :
    fromAdvanced R σ p ∈ region ∧
    (fromAdvanced R σ p).2 / |(fromAdvanced R σ p).2| = σ ∧
    advanced R (fromAdvanced R σ p) = p := by
  have hσ : σ ≠ 0 := by intro h; simp [h] at hs
  have hv := mul_ne_zero hσ (exp_pos (p.1 / (2*R))).ne'
  have he : (fromAdvanced R σ p).1 * (fromAdvanced R σ p).2 = -relation (p.2/R) :=
    div_mul_cancel₀ _ hv
  have hx := div_pos hp hR
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
  · change (fromAdvanced R σ p).1 * (fromAdvanced R σ p).2 < 1
    rw [he]
    linarith [KruskalRadius.range hx]
  · simp only [fromAdvanced, abs_mul, hs, abs_of_pos (exp_pos _), one_mul,
      mul_div_cancel_right₀ _ (exp_pos _).ne']
  · change 2 * R * log (σ * exp (p.1 / (2*R))) = p.1
    rw [log_mul hσ (exp_pos _).ne', ← log_abs σ, hs, log_one, zero_add, log_exp]
    field_simp
  · change R * inverse (-((fromAdvanced R σ p).1 * (fromAdvanced R σ p).2)) = p.2
    rw [he, neg_neg, left hx]
    field_simp

theorem recover (hR : 0 < R) (hz : z ∈ region) (hv : z.2 ≠ 0) :
    fromAdvanced R (z.2 / |z.2|) (advanced R z) = z := by
  have h : z.2 / |z.2| * exp (2 * R * log z.2 / (2 * R)) = z.2 := by
    rw [mul_div_cancel_left₀ _ (by positivity : 2 * R ≠ 0), exp_log_eq_abs hv,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hv)]
  simp only [fromAdvanced, advanced, radius, h, mul_div_cancel_left₀ _ hR.ne']
  rw [show relation (scale z) = _ from equation hz, neg_neg, mul_div_cancel_right₀ _ hv]

/-- Tangent map, including the radial component at U=0. -/
def velocity (R : ℝ) (z X : Plane) : Plane :=
  (2 * R * (X.2 / z.2), R * ((scale z * exp (scale z))⁻¹ * -(X.1 * z.2 + z.1 * X.2)))

theorem tangent (R : ℝ) {u v : ℝ → ℝ} {s du dv : ℝ}
    (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s)
    (hd : (u s, v s) ∈ region) (hn : v s ≠ 0) :
    HasDerivAt (fun t => advanced R (u t, v t)) (velocity R (u s, v s) (du,dv)) s := by
  have hr := (derivative (argument_gt hd)).comp s (hu.mul hv).neg
  exact ((hv.log hn).const_mul (2 * R)).prodMk (hr.const_mul R)

end
end FromAxioms.KruskalChart
