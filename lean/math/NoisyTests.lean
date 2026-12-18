import math.TestCones

/-!
# Separating tests with valid odds can miss an invalid conditional state

The two answers to a noisy bit test have probabilities (2/3, 1/3)
and (1/3, 2/3). They distinguish weighted preparations. Modify the
classical table by adding its 00 entry times the matrix [1,-1;-1,1].
Both marginals survive, as does every accessible probability. The
product of two zero outcomes is no longer attainable.
-/
namespace Theory.NoisyTests
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

abbrev Bit := classicalSystem 2
abbrev Joint := classicalSystem (2*2)
abbrev V := Bit.Space

def test (a b : ℝ) : Module.Dual ℝ V := a • readAt 0 + b • readAt 1

theorem test_apply (a b : ℝ) (x) : test a b x = a * readAt 0 x + b * readAt 1 x := rfl

def choices : Tests Bit := {test (2/3) (1/3),test (1/3) (2/3)}

theorem total (x : V) : (mass 2).total x = readAt 0 x + readAt 1 x := by
  rw [mass_apply,Fin.sum_univ_two]; rfl

def noisy : TestsFor Bit where
  tests := choices
  total := (mass 2).total
  valid := by
    rintro _ (rfl|rfl) x hx <;> rw [test_apply] <;>
      exact add_nonneg (mul_nonneg (by norm_num) (hx 0)) (mul_nonneg (by norm_num) (hx 1))
  complement := by
    rintro _ (rfl|rfl)
    · right
      apply LinearMap.ext
      intro x
      rw [LinearMap.sub_apply,total,test_apply,test_apply]; ring
    · left
      apply LinearMap.ext
      intro x
      rw [LinearMap.sub_apply,total,test_apply,test_apply]; ring
  separates := by
    intro x _ y _ he
    have ha := he (test (2/3) (1/3)) (Or.inl rfl)
    have hb := he (test (1/3) (2/3)) (Or.inr rfl)
    simp only [test_apply] at ha hb
    apply (classicalEquiv 2).injective
    funext i
    change readAt i x = readAt i y
    fin_cases i <;> norm_num <;> linarith

def entry (i j : Fin 2) : Module.Dual ℝ Joint.Space :=
  read (finProdFinEquiv (i,j))

def d : V := outcome 0 - outcome 1
end
end Theory.NoisyTests
