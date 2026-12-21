import math.BilocalSource
import math.BilocalModes
import math.SqueezeLadder

/-!
# The closed quadratic graphs obey the squeezing ladder

The graphs are defined on the entire sector. Testing first on a
dense set proves the adjoint identity on the closures, so uniqueness
of the driven solution will hold among all strong solutions.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open SingletFamilies PairRemoval WordOperators CyclicIsometry Squeezing
open scoped InnerProductSpace

variable {D : ℕ} {I H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K} {i : I}
  (v : Realizes (D:ℂ)⁻¹ x f)
include v

theorem dual (i : I) : Adjoints (up D i f) (down D x i f) :=
  ⟨(pairs f _).isClosed_topologicalClosure,(pairs f _).isClosed_topologicalClosure,
    fun h k => close_both (pairing v i) h k⟩

theorem ladder (d : 0 < D) (e : ⟪x i,x i⟫_ℂ = 1) :
    Ladder (up D i f) (down D x i f) D (level D i f) := by
  have z : level D i f 0 = f (tower i 0) := by simp [level,coeff]
  exact ⟨dual v i,z.symm ▸ unit v i,empty D x i f,raise D i f,lower d i e f⟩

variable [CompleteSpace K]

theorem fields (s : Total f) (i : I) :
    up D i f = (operator f (addMode D i f)).closure.graph ∧
    down D x i f = (operator f (dropMode D x i f)).closure.graph :=
  ⟨(closure_graph s (pairing v i)).symm,(closure_graph s (reverse (pairing v i))).symm⟩

end
end Theory.BilocalSource
