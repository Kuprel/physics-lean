import math.GardingDomain
import math.PoincareBrackets
import math.MomentumCasimir

/-!
# Infinitesimal Poincaré symmetry on a common dense domain

Each generator is an endomorphism of the subspace of smooth vectors.
The bracket is the real Lie bracket. Multiplication by −i gives the
corresponding symmetric generators in the exponential convention.
-/
namespace Theory.PoincareDomain
open SpinPoincare SpinFrame SharpMass PoincareCocycle
open scoped Matrix.Norms.Operator InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Action H)

def generator (i : Gen) : Module.End ℂ (domain U) where
  toFun x := ⟨d U (basis i) x.val, invariant_derivative x.property _⟩
  map_add' x y := by
    apply Subtype.ext
    change d U (basis i) (x.val + y.val) = d U (basis i) x.val + d U (basis i) y.val
    unfold d
    exact (by simpa only [map_add] using!
      ((derivative x.property (basis i)).add (derivative y.property (basis i))).deriv)
  map_smul' c x := by
    apply Subtype.ext
    change d U (basis i) (c • x.val) = c • d U (basis i) x.val
    unfold d
    simpa only [map_smul] using! ((derivative x.property (basis i)).const_smul c).deriv

theorem commutators (x : H) (hx : x ∈ domain U) (i j : Gen) :
    d U (basis i) (d U (basis j) x) - d U (basis j) (d U (basis i) x) =
      bracket (fun k => d U (basis k) x) i j := by
  obtain ⟨f,h⟩ := hx
  rw [h.commutator]
  have he (k : Gen) : d U (basis k) x = fderiv ℝ f (point 1) (axis k) := (h.rate _).deriv
  rw [show cross (basis i).tangent (basis j).tangent - cross (basis j).tangent (basis i).tangent =
    bracket axis i j from tangents i j, map_bracket]
  simp_rw [he]

theorem algebra (i j : Gen) :
    generator U i * generator U j - generator U j * generator U i =
      bracket (generator U) i j := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (commutators U _ x.property i j).trans ?_
  cases i <;> cases j <;> rfl

variable [CompleteSpace H] {U}

theorem poincare (h : Eligible U) :
    Dense (domain U : Set H) ∧
    (∀ g x, x ∈ domain U → U g x ∈ domain U) ∧
    (∀ i j, generator U i * generator U j - generator U j * generator U i =
      bracket (generator U) i j) ∧
    (∀ x ∈ domain U, ∀ g i, momentum U i (U g x) =
      ∑ j, matrix g.linear i j • U g (momentum U j x)) ∧
    ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ domain U, casimir U x = (m^2 : ℂ) • x :=
  ⟨dense h.strong, fun g _ hx => invariant U hx g, algebra U, fun _ hx => vector hx, sharp h⟩

end
end Theory.PoincareDomain
