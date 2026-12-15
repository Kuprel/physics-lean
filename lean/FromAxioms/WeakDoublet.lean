import FromAxioms.Charges

/-!
# The unbroken generator on weak doublets

Use the defining two-dimensional representation of SU(2) in Hermitian
generator conventions. A scalar doublet of hypercharge 1/2 selects the
lower component as its nonzero vacuum. Fix the unit by the charge of the
raising operator in the adjoint representation.
-/
namespace FromAxioms.WeakDoublet

open Matrix Charges
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ

def upper : Mat := Matrix.single 0 1 1

def third : Mat := !![1 / 2, 0; 0, -1 / 2]

def generator (T : Mat) (b Y : ℝ) : Mat := T + ((b * Y : ℝ) : ℂ) • (1 : Mat)

def vacuum (v : ℂ) : Vec := Pi.single 1 v

theorem stabilizer {T : Mat} (herm : T.IsHermitian) (tr : T.trace = 0)
    {v : ℂ} (hv : v ≠ 0) (b : ℝ) :
    generator T b (1/2) *ᵥ vacuum v = 0 ↔ T = (b : ℂ) • third := by
  rw [vacuum, Matrix.mulVec_single]
  constructor
  · intro h
    have c := (smul_eq_zero.mp h).resolve_left (by simpa using hv)
    have a := congrFun c 0
    have d := congrFun c 1
    simp [generator] at a d
    rw [trace_fin_two] at tr
    have low := (herm.apply 1 0).symm
    rw [a, star_zero] at low
    ext i j
    fin_cases i <;> fin_cases j <;> simp [third, a, low]
    · linear_combination tr - d
    · linear_combination d
  · rintro rfl
    ext i
    fin_cases i <;> simp [generator, third]
    ring

theorem adjoint (b : ℝ) :
    (b : ℂ) • third * upper - upper * ((b : ℂ) • third) = (b : ℂ) • upper := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [third, upper, Matrix.single_apply]
  ring

theorem normalized {T : Mat} (herm : T.IsHermitian) (tr : T.trace = 0)
    {v : ℂ} (hv : v ≠ 0) {b : ℝ} (neutral : generator T b (1/2) *ᵥ vacuum v = 0)
    (unit : T * upper - upper * T = upper) : T = third ∧ b = 1 := by
  have h := (stabilizer herm tr hv b).mp neutral
  rw [h, adjoint] at unit
  have eq := congrArg (fun A : Mat => (A 0 1).re) unit
  have hb : b = 1 := by simpa [upper] using eq
  simp [h, hb]

def high (Y : ℝ) := Y + 1 / 2
def low (Y : ℝ) := Y - 1 / 2

theorem doublet (Y : ℝ) :
    generator third 1 Y = diagonal ![(high Y : ℂ), (low Y : ℂ)] ∧
      high Y - low Y = 1 ∧ (high Y + low Y) / 2 = Y := by
  refine ⟨?_, by unfold high low; ring, by unfold high low; ring⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, third, high, low] <;> ring

theorem family_charges (Yq Yl : ℝ) :
    down (high Yq) = low Yq ∧ neutrino (low Yl) = high Yl ∧
    family (high Yq) (low Yl) = generic Yq (high Yq) (low Yq) Yl (low Yl) ∧
    (Consistent (family (high Yq) (low Yl)) ↔ Yq = 1 / 6 ∧ Yl = -1 / 2) := by
  refine ⟨by unfold down high low; ring, by unfold neutrino high low; ring, ?_, ?_⟩
  · rw [family_eq_generic, show high Yq - 1/2 = Yq by unfold high; ring,
      show low Yl + 1/2 = Yl by unfold low; ring]
    congr 1
    unfold high low
    ring
  rw [charges_forced]
  unfold high low
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end
end FromAxioms.WeakDoublet
