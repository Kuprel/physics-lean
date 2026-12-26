import Mathlib
import math.Irreducible

/-!
# Static two-graviton cut between massive scalars

Use a common transverse frame in the threshold limit. With x the
polar cosine and a the positive crossed-channel mass parameter, the
scalar Compton matrix on this plane has eigenvalues 1+2(1−x²)/d
and 1. The gravitational Compton rule squares the photon tensor.
-/
namespace Theory.GravityCut
noncomputable section
open Real MeasureTheory Matrix

abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ
def pol (i : Fin 2) : Plane := ![!![1,0;0,-1], !![0,1;1,0]] i

theorem transverse_basis (i j : Fin 2) :
    (pol i)ᵀ = pol i ∧ trace (pol i) = 0 ∧ trace (pol i * pol j) = if i = j then 2 else 0 := by
  constructor
  · ext p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [pol]
  fin_cases i <;> fin_cases j <;>
    norm_num [pol,trace,Matrix.diag,Fin.sum_univ_two]

def den (a x : ℝ) := x^2+a^2
def h (a : ℝ) := 1+a^2
def w (a x : ℝ) := 1 + 2*(1-x^2)/den a x
def photon (a x : ℝ) : Plane := !![w a x,0;0,1]

/-- Each polarization contributes 1/√2 to the normalization. -/
def pair (a x : ℝ) (i j : Fin 2) :=
  den a x * trace (pol i * photon a x * pol j * (photon a x)ᵀ) / 2

theorem positive {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < den a x := by unfold den; positivity

theorem entries {a : ℝ} (ha : 0 < a) (x : ℝ) :
    pair a x 0 0 = (h a ^2 + (1-x^2)^2)/den a x ∧
    pair a x 1 1 = (h a ^2 - (1-x^2)^2)/den a x ∧
    pair a x 0 1 = 0 ∧ pair a x 1 0 = 0 := by
  have hn := positive ha x
  have e : (photon a x)ᵀ = photon a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [photon]
  simp only [pair,e]
  simp [photon,pol,trace,Matrix.diag,Fin.sum_univ_two,w]
  constructor <;> field_simp <;> unfold den h <;> ring

def sumPol (a b x : ℝ) := ∑ i, ∑ j, pair a x i j * pair b x i j
def numerator (a b x : ℝ) := (1-x^2)^4 + (h a * h b)^2
def kernel (a b x : ℝ) := numerator a b x / (den a x * den b x)

theorem helicities {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    sumPol a b x = 2 * kernel a b x := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := entries ha x
  obtain ⟨b₁,b₂,b₃,b₄⟩ := entries hb x
  simp only [sumPol,Fin.sum_univ_two,a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,kernel,numerator]
  ring

def cut (a b : ℝ) := (∫ x in (-1:ℝ)..1, sumPol a b x)/2 / (h a * h b)

theorem cont_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Continuous (kernel a b) :=
  Continuous.div₀ (by unfold numerator; fun_prop) (by unfold den; fun_prop)
    (fun x => (mul_pos (positive ha x) (positive hb x)).ne')

theorem reduce {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cut a b = 2 * (∫ x in (0:ℝ)..1, kernel a b x) / (h a * h b) := by
  have t := cont_kernel ha hb
  have he (x : ℝ) : kernel a b (-x) = kernel a b x := by simp [kernel,numerator,den]
  have i := intervalIntegral.integral_comp_neg (kernel a b) (a := (0:ℝ)) (b := 1)
  simp only [he,neg_zero] at i
  rw [cut,funext (helicities ha hb),intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (t.intervalIntegrable (-1) 0)
      (t.intervalIntegrable 0 1),← i]
  ring

end
end Theory.GravityCut
