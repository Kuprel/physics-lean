import FromAxioms.AnomalyTraces

/-!
# The scalar and Yukawa parts of the low-dimension formula

With the listed family and one doublet, enumerate all hypercharge-neutral
left-right couplings to a single Higgs field or its conjugate. Classify
the potential by weak symmetry and degree at most four, using only its
restriction to one real line. The polynomial cutoff and cast are inputs.
-/
namespace FromAxioms.HiggsTerms
open Charges AnomalyTraces Complex
noncomputable section

inductive Doublet | quark | lepton deriving DecidableEq
inductive Singlet | up | down | electron deriving DecidableEq
inductive Scalar | direct | conjugate deriving DecidableEq

def left (q e : ℝ) : Doublet → ℝ
  | .quark => (q + down q)/2
  | .lepton => (neutrino e + e)/2

def right (q e : ℝ) : Singlet → ℝ
  | .up => q
  | .down => down q
  | .electron => e

def charge : Scalar → ℝ
  | .direct => 1/2
  | .conjugate => -1/2

theorem yukawa {q e : ℝ} (h : Cancel (family q e))
    (L : Doublet) (R : Singlet) (H : Scalar) :
    -left q e L + charge H + right q e R = 0 ↔
      (L = .quark ∧ R = .up ∧ H = .conjugate) ∨
      (L = .quark ∧ R = .down ∧ H = .direct) ∨
      (L = .lepton ∧ R = .electron ∧ H = .direct) := by
  obtain ⟨rfl,rfl⟩ := (family_cancel q e).mp h
  cases L <;> cases R <;> cases H <;> norm_num [left,right,charge,down,neutrino] <;> decide

theorem bare_mass_forbidden {q e : ℝ} (h : Cancel (family q e))
    (L : Doublet) (R : Singlet) : -left q e L + right q e R ≠ 0 := by
  obtain ⟨rfl,rfl⟩ := (family_cancel q e).mp h
  cases L <;> cases R <;> norm_num [left,right,down,neutrino]

/-- Standard action of SU(2) in complex coordinates. -/
def Invariant (V : ℂ → ℂ → ℝ) := ∀ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 →
  ∀ x y : ℂ, V (a*x - star b*y) (b*x + star a*y) = V x y

def radiusSq (x y : ℂ) : ℝ := ‖x‖^2 + ‖y‖^2

theorem radial (V : ℂ → ℂ → ℝ) (h : Invariant V) (x y : ℂ) :
    V x y = V (Real.sqrt (radiusSq x y)) 0 := by
  let r := Real.sqrt (radiusSq x y)
  have hn : r^2 = radiusSq x y := Real.sq_sqrt (by unfold radiusSq; positivity)
  by_cases hr : r = 0
  · rw [hr] at hn
    unfold radiusSq at hn
    have hx : x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y‖])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x‖])
    simp [hx,hy,radiusSq]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hunit : ‖x / (r : ℂ)‖ ^ 2 + ‖y / (r : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div,norm_div,div_pow,div_pow,← add_div,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,hn]
    exact div_self (hn ▸ pow_ne_zero 2 hr : radiusSq x y ≠ 0)
  simpa [div_mul_cancel₀ _ hrc] using h _ _ hunit (r : ℂ) 0

theorem potential (V : ℂ → ℂ → ℝ) (h : Invariant V) (a b c d e : ℝ)
    (line : ∀ t : ℝ, V t 0 = a + b*t + c*t^2 + d*t^3 + e*t^4) (x y : ℂ) :
    V x y = a + c * radiusSq x y + e * radiusSq x y ^ 2 := by
  have even (t : ℝ) : V (-t : ℝ) 0 = V t 0 := by
    simpa using h (-1) 0 (by simp) t 0
  let r := Real.sqrt (radiusSq x y)
  have hr : r^2 = radiusSq x y := Real.sq_sqrt (by unfold radiusSq; positivity)
  rw [radial V h]
  change V r 0 = _
  have hs := even r
  rw [line,line] at hs
  rw [line,← hr]
  linarith

end
end FromAxioms.HiggsTerms

