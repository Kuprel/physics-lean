import FromAxioms.SpinTwoSource
import FromAxioms.MaxwellAction

/-!
# Converting the density source to metric stress

A square-zero parameter records the complete first-order increment. Keeping
s² det(g⁻¹) fixed determines the change of volume without choosing a square
root in the coefficient ring. Only the increment is unique. Cancelling the
square-zero parameter itself would be invalid.
-/
namespace FromAxioms.DensityVariation

open Matrix Curvature FirstOrderAction PalatiniVariation SpinTwoSource
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
  (g gi B : Mat n A) (s t : A)

def volumeRate := -((1/2 : ℝ) • pair B g) * s

theorem twice (x : A) : 2 * ((1/2 : ℝ) • x) = x := by
  rw [two_mul, ← add_smul]
  norm_num

omit [Algebra ℝ A] in
theorem determinant (hg : gᵀ = g) (hi : g * gi = 1) (ht : t^2 = 0) :
    (gi + t • B).det = (1 + pair B g * t) * gi.det := by
  have e : gi + t • B = (1 + t • (B * g)) * gi := by
    rw [add_mul, one_mul, Matrix.smul_mul, mul_assoc, hi, mul_one]
  rw [e, det_mul, det_one_add_smul, ht, mul_zero, add_zero, pair_comm,
    MaxwellAction.trace_pair, hg, trace_mul_comm g B]

theorem volume (hg : gᵀ = g) (hi : g * gi = 1) (ht : t^2 = 0) (hs : IsUnit s) (v : A) :
    (s + t * v)^2 * (gi + t • B).det = s^2 * gi.det ↔
      t * v = t * volumeRate g B s := by
  have hdet : IsUnit gi.det := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨g.det, by rw [mul_comm, ← det_mul, hi, det_one]⟩
  have e : (s + t*v)^2 * (1 + pair B g*t) =
      s^2 + s * (2 * (t*v - t * volumeRate g B s)) := by
    unfold volumeRate
    linear_combination (v^2 + 2*s*v*pair B g + t*v^2*pair B g) * ht -
      s^2*t * twice (pair B g)
  rw [determinant g gi B t hg hi ht, ← mul_assoc, e]
  constructor
  · intro h
    have h' := hdet.mul_right_cancel h
    have z := hs.mul_left_cancel (show s * (2 * (t*v - t * volumeRate g B s)) = s * 0 by
      rw [mul_zero]; exact add_left_cancel (h'.trans (add_zero _).symm))
    have hz := congrArg (fun x : A => (1/2 : ℝ) • x) z
    rw [smul_zero, ← mul_smul_comm, twice] at hz
    exact sub_eq_zero.mp hz
  · intro h
    rw [h,sub_self,mul_zero,mul_zero,add_zero]

/-- For a genuine first-order volume change, the linear variation used
in the metric equation is forced by multiplying out the density. -/
theorem density (hg : gᵀ = g) (hi : g * gi = 1) (ht : t^2 = 0) (hs : IsUnit s) (v : A)
    (hv : (s + t*v)^2 * (gi + t • B).det = s^2 * gi.det) :
    (s + t*v) • (gi + t • B) = s • gi + t • densityChange g gi s B := by
  rw [(volume g gi B s t hg hi ht hs v).mp hv, densityChange, volumeRate]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination -((1/2 : ℝ) • pair B g) * s * B i j * ht

/-- Trace reversal converts the source against the density to the
stress against the inverse metric. -/
def reverse (τ : Mat n A) := τ - ((1/2 : ℝ) • pair gi τ) • g

theorem convert_stress (τ : Mat n A) :
    pair (densityChange g gi s B) τ = s * pair B (reverse g gi τ) := by
  rw [densityChange,pair_smul,sub_pair,pair_smul,reverse,pair_sub,
    pair_comm B (_ • g),pair_smul,pair_comm g B]
  simp only [Algebra.smul_def]
  ring

theorem source_metric (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A) (κ : ℝ)
    (η h : Mat n A) :
    quadratic δ Γ κ (η + t • densityChange g gi s B) h =
      quadratic δ Γ κ η h + t * ((-1/2 : ℝ) • (s * pair B (reverse g gi (source Γ κ)))) := by
  rw [response δ Γ κ η h (densityChange g gi s B) t, convert_stress]

end
end FromAxioms.DensityVariation
