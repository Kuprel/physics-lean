import math.StarGates
import math.SiteAxes
import math.QuantumLinks
import math.WeightedReachability

/-!
# Register calibration on independent inputs

Calibration can be checked entirely on products of single-site states.
No response to an entangled input is used. The matrix, the weight and
the action of a routed pair device then have unique linear extensions.
-/
namespace Theory.RegisterCalibration
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli StateAutomorphisms ModelOperations
  QuantumTheory PairFromModel PairWigner

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F)
  {n : ℕ}

local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

def Products (P : E → Prop) : Prop :=
  ∀ a : Fin (n+1) → BitMat, (∀ i, a i ∈ densities (Fin 2)) →
    ∀ x, matrix T b n x = piKron a → P x

/-- Agreement on all product probes determines the whole linear map. -/
theorem matrix_ext {f g : E →ₗ[ℝ] M}
    (h : Products T b (n := n) fun x => f x = g x) : f = g := by
  let C := matrix T b n
  have left (x) : C.leftInverse (C x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (matrix_injective T b n)) x
  ext x : 1
  have eq : (f.comp C.leftInverse) (C x) = (g.comp C.leftInverse) (C x) := by
    apply LocalExperiments.product_span _ (matrix_hermitian T b x)
    intro a ha
    have herm : (piKron a).IsHermitian := by
      rw [Matrix.IsHermitian,piKron_star]
      exact congrArg piKron (funext fun k => (ha k).1.isHermitian.eq)
    obtain ⟨z,hz⟩ := matrix_onto T b herm
    rw [← hz,LinearMap.comp_apply,LinearMap.comp_apply,left]
    exact h a ha z hz
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,left] at eq

theorem scalar_ext {f g : Module.Dual ℝ E}
    (h : Products T b (n := n) fun x => f x = g x) : f = g := by
  have eq : f.smulRight (1 : M) = g.smulRight (1 : M) := by
    apply matrix_ext T b (n := n)
    intro a ha x hx
    simp only [LinearMap.smulRight_apply,h a ha x hx]
  ext x
  exact smul_left_injective ℝ (one_ne_zero : (1 : M) ≠ 0) (LinearMap.congr_fun eq x)

theorem routing {f g : Module.End ℝ E}
    (h : Products T b (n := n) fun x => matrix T b n (f x) = matrix T b n (g x)) :
    f = g := by
  have eq : (matrix T b n).comp f = (matrix T b n).comp g := matrix_ext T b h
  exact LinearMap.ext fun x => matrix_injective T b n (LinearMap.congr_fun eq x)

variable (O : Operations (F (size n)).Space)

theorem preparations_eq (w : Apart.Weight (F (size n))) (hs : O.states = Apart.base w)
    (hw : Products T b (n := n) fun x => w.total x = (matrix T b n x).trace.re) :
    O.states = preparations T b n := by
  have eq : w.total = weight T b n := scalar_ext T b hw
  rw [hs,Apart.base,preparations,eq]
end
end Theory.RegisterCalibration
