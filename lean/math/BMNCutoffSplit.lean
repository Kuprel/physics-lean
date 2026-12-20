import math.BMNCutoffCriterion
import math.BMNCutoffWeights

/-!
# Isolating the cutoff factor in the scalar energy test
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Real Modes
variable {M n : ℕ} {g z e : ℝ}

/-- With z = 1/J this is the squared number of pairs divided by charge. -/
def load (M : ℕ) (z : ℝ) := z * count M ^ 2

def slope (g : ℝ) := √g/2

def offset (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) := (system M g n e z).a

def crossTerm (M : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  total M g n e (light g) (heavy g) / count M

def mainTerm (M : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  total M g n e (heavy g) (heavy g) / count M^2

def detPart (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) :=
  z * crossTerm M g n e ^ 2 - offset M g n e z * mainTerm M g n e

def initial (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) :=
  light g n ^ 2 - offset M g n e z * heavy g n ^ 2

def change (M : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  2*light g n*heavy g n*crossTerm M g n e/count M - light g n ^ 2 * mainTerm M g n e

def value (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) :=
  (system M g n e z).numerator (light g n) (heavy g n)

theorem split_det (M n : ℕ) (g e z : ℝ) :
    (system M g n e z).det = offset M g n e z + load M z * detPart M g n e z := by
  have t := count_pos M
  simp only [System.det,system,offset,load,detPart,crossTerm,mainTerm]
  field_simp
  ring

theorem split_value (M n : ℕ) (g e z : ℝ) :
    value M g n e z = initial M g n e z + load M z * change M g n e := by
  have t := count_pos M
  simp only [value,System.numerator,System.left,System.right,system,initial,offset,load,
    change,crossTerm,mainTerm]
  field_simp
  ring

def response (g : ℝ) (n : ℕ) (e z : ℝ) := (e-bulkEnergy g n)/z

theorem response_eq (hg : 0 ≤ g) (hn : n ≤ M) (hz : 0 < z) (r : Regular g n e)
    (h : Level M g z e) :
    response g n e z * (system M g n e z).det = value M g n e z := by
  have a := necessary hg hn r h
  rw [test,System.scalar,sub_eq_zero] at a
  rw [response,div_mul_eq_mul_div,div_eq_iff hz.ne',mul_comm (value _ _ _ _ _)]
  exact a

theorem isolate (hg : 0 ≤ g) (hn : n ≤ M) (hz : 0 < z) (r : Regular g n e)
    (h : Level M g z e) :
    response g n e z * offset M g n e z - initial M g n e z =
      load M z * (change M g n e - response g n e z * detPart M g n e z) := by
  have a := response_eq hg hn hz r h
  rw [split_det,split_value] at a
  linear_combination a

end
end Theory.PlaneWave.Cutoff
