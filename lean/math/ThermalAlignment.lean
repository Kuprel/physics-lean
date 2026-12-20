import math.ThermalFrame
import math.ThermalOrbit

/-!
# Radial alignment from four angular readings

The two chiral frames can initially be related by any real matrix
of determinant one. Specify the positive branch of the first row.
If the angular norm defines the same radius in four occupied states,
the relative matrix is uniquely fixed. The four probes suffice for
arbitrary subsequent values of the two local stresses.
-/
namespace Theory.ThermalCircle.Frame
noncomputable section
set_option autoImplicit false
open Matrix AdSGlobal BTZQuotient
open scoped Matrix.Norms.Operator

def around (Q : QuadraticForm ℝ Mat) (X : SL) (a b : ℝ) :=
  Q ((hill a).val * X.val - X.val * (hill b).val)

variable {Q : QuadraticForm ℝ Mat} {X : SL} {r : ℝ}

theorem angular_formula (h : FrameLaw Q) (X : SL) (a b : ℝ) :
    around Q X a b =
      X.val 0 1 ^ 2 + a*(1-X.val 1 1 ^ 2) + b*(1-X.val 0 0 ^ 2) + a*b*X.val 1 0 ^ 2 := by
  rw [around,h.forced]
  have e := X.property
  rw [det_fin_two] at e
  simp only [hill,det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  norm_num
  linear_combination (a+b)*e

def rates (j k : ℕ) :=
  let E := ThermalCircle.plus 48 (Orbit.member j k)
  let F := ThermalCircle.minus 48 (Orbit.member j k)
  (BTZQuotient.left 16 1 (mass 16 E F) (angular E F),
    BTZQuotient.right 16 1 (mass 16 E F) (angular E F))

theorem rates_eq (j k : ℕ) : rates j k = ((k:ℝ)/4,(j:ℝ)/4) := by
  simp only [rates,(Orbit.charges j k).1,(Orbit.charges j k).2,
    (Wave.charge_pair (by norm_num : (16:ℝ) ≠ 0) 1 j k).1,
    (Wave.charge_pair (by norm_num : (16:ℝ) ≠ 0) 1 j k).2]
  apply Prod.ext <;> dsimp <;> ring

def consistent (Q : QuadraticForm ℝ Mat) (X : SL) (r : ℝ) :=
  ∀ j ∈ ({1,2} : Finset ℕ), ∀ k ∈ ({1,2} : Finset ℕ),
    around Q X (rates j k).1 (rates j k).2 = r^2

theorem alignment (h : FrameLaw Q) (hx : 0 < X.val 0 0) (hy : 0 < X.val 0 1)
    (hr : 0 < r) : consistent Q X r ↔ X = base r := by
  constructor
  · intro t
    have p := t 1 (by decide) 1 (by decide)
    have q := t 1 (by decide) 2 (by decide)
    have s := t 2 (by decide) 1 (by decide)
    have u := t 2 (by decide) 2 (by decide)
    simp only [angular_formula h,rates_eq,Nat.cast_one,Nat.cast_ofNat] at p q s u
    have z : X.val 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have y : X.val 0 1 = r := (sq_eq_sq₀ hy.le hr.le).mp (by linarith)
    have x : X.val 0 0 = 1 := (sq_eq_sq₀ hx.le zero_le_one).mp (by linarith)
    have w := X.property
    rw [det_fin_two,z,x,one_mul,mul_zero,sub_zero] at w
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [base,x,y,z,w]
  · rintro rfl j _ k _
    rw [angular_formula h]
    simp [base]

theorem independent (h : FrameLaw Q) (r a b : ℝ) : around Q (base r) a b = r^2 := by
  rw [angular_formula h]
  simp [base]

end
end Theory.ThermalCircle.Frame
