import FromAxioms.EulerPair

/-!
# The Euler polynomial in curvature components

Write K i j a b for Rᵃᵇᵢⱼ. Tracing one upper and one lower slot
gives the Ricci endomorphism. Tracing both gives the scalar.
Cross-contracting two K's gives Riemann squared by pair exchange.
The double alternating contraction is evaluated with its full signs.
No choice of metric signature enters the calculation.
-/
namespace FromAxioms.EulerContractions
noncomputable section
open Matrix Curvature CharacteristicForm EulerPair FirstOrderAction

abbrev Tensor (A : Type*) := Fin 4 → Fin 4 → Block A
variable {A : Type*} [CommRing A] (K : Tensor A)

def contraction : Block A := Matrix.of fun i a => ∑ j, K j i j a
def doubleTrace := (contraction K).trace
def contractedSq := (contraction K * contraction K).trace
def riemannSq := ∑ i, ∑ j, ∑ a, ∑ b, K i j a b * K a b i j

def alternating := 8 * (pf (K 0 1) (K 2 3) - pf (K 0 2) (K 1 3) + pf (K 0 3) (K 1 2))

variable [Algebra ℝ A]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem euler (ha : ∀ i j, K i j = -K j i) (hb : ∀ i j, (K i j)ᵀ = -K i j) :
    alternating K = riemannSq K - 4 * contractedSq K + doubleTrace K ^ 2 := by
  have h₁ (i : Fin 4) (a b : Fin 4) : K i i a b = 0 :=
    eq_zero_of_eq_neg (congrFun (congrFun (ha i i) a) b)
  have h₂ (a b i : Fin 4) : K a b i i = 0 :=
    eq_zero_of_eq_neg (congrFun (congrFun (hb a b) i) i)
  have h₃ (i j a b : Fin 4) (h : j < i) : K i j a b = -K j i a b :=
    congrFun (congrFun (ha i j) a) b
  have h₄ (a b i j : Fin 4) (h : j < i) : K a b i j = -K a b j i :=
    congrFun (congrFun (hb a b) j) i
  simp only [alternating,pf,riemannSq,contractedSq,doubleTrace,Matrix.trace,
    contraction,diag_apply,Matrix.mul_apply,Matrix.of_apply,Fin.sum_univ_four]
  simp (disch := decide) only [h₁,h₂,h₃,h₄,mul_zero,zero_add,add_zero]
  ring

end
end FromAxioms.EulerContractions
