import FromAxioms.OperationalRegisters
import FromAxioms.WeightedReachability

/-!
# Register calibration on independent inputs

Calibration can be checked entirely on products of single-site states.
No response to an entangled input is used. The matrix, the weight and
the action of a routed pair device then have unique linear extensions.
-/
namespace FromAxioms.RegisterCalibration
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli StateAutomorphisms ModelOperations
  SourceNode QuantumTheory PairFromModel PairWigner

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

theorem readout (C : E →ₗ[ℝ] M) (record : SourceNode.A6 O C)
    (h : Products T b (n := n) fun x => C x = matrix T b n x) :
    SourceNode.A6 O (matrix T b n) := by
  rw [← matrix_ext T b h]
  exact record

/-- Assemble the register interface from the same product calibration
at each size. Mixing tests is an extra circuit rule, separate from A1
which concerns preparations. -/
theorem devices (family : Family F) (D : Changes) (J : Chart)
    (w : ∀ n, Apart.Weight (F (size n)))
    (C : ∀ n, (F (size n)).Space →ₗ[ℝ] Register (n+1))
    (hs : ∀ n, 1 ≤ n → (family (size n)).states = Apart.base (w n))
    (hw : ∀ n, 1 ≤ n → Products T b (n := n) fun x =>
      (w n).total x = (matrix T b n x).trace.re)
    (agree : ∀ n, 1 ≤ n → Products T b (n := n) fun x => C n x = matrix T b n x)
    (mix : ∀ n, 1 ≤ n → measurement_mixtures (family (size n)))
    (a3 : ∀ n, 1 ≤ n → A3 (family (size n)))
    (a6 : ∀ n, 1 ≤ n → A6 (family (size n)) (C n))
    (a13 : A13 T family) (a14 : A14 T family b D J) :
    OperationalRegisters.Devices T b D J family where
  states n hn := preparations_eq T b _ (w n) (hs n hn) (hw n hn)
  read n hn := readout T b _ (C n) (a6 n hn) (agree n hn)
  circuits n hn := ⟨mix n hn,a3 n hn⟩
  pair := a14
  idle := a13

end
end FromAxioms.RegisterCalibration
