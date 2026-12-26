import Mathlib
import math.Irreducible

/-!
# Charged fields on the algebraic exterior algebra

Use arbitrary one-particle vectors and linear functionals. The vacuum is
the unit. Charge is measured by the character of the global phase action.
The two sectors carry reciprocal characters.
-/
namespace Theory.ChargedExterior
noncomputable section
open ExteriorAlgebra
open CliffordAlgebra (contractLeft contractLeft_one contractLeft_ι_mul contractLeft_comm)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev Fock (V : Type*) [AddCommGroup V] [Module ℂ V] := ExteriorAlgebra ℂ V

def field (a : Module.Dual ℂ V) (v : V) : Module.End ℂ (Fock V) :=
  contractLeft (Q := 0) a + LinearMap.mulLeft ℂ (ι ℂ v)

theorem act (a : Module.Dual ℂ V) (v : V) (w : Fock V) :
    field a v w = contractLeft (Q := 0) a w + ι ℂ v * w := rfl

theorem car (a b : Module.Dual ℂ V) (u v : V) (w : Fock V) :
    field a u (field b v w) + field b v (field a u w) = (a v + b u) • w := by
  have he := congrArg (fun z : Fock V => z * w) (ι_add_mul_swap (R := ℂ) u v)
  simp only [add_mul,mul_assoc,zero_mul] at he
  simp only [act,map_add,add_smul]
  rw [show contractLeft (Q := 0) a (ι ℂ v * w) = a v • w - ι ℂ v * contractLeft a w from
        contractLeft_ι_mul a v w,
      show contractLeft (Q := 0) b (ι ℂ u * w) = b u • w - ι ℂ u * contractLeft b w from
        contractLeft_ι_mul b u w,
      contractLeft_comm a b w, eq_neg_of_add_eq_zero_left he]
  abel

def vacuum : Fock V →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨0, fun _ => by simp⟩

theorem vacuum_zero (v : V) : vacuum (ι ℂ v) = 0 := by
  rw [vacuum,lift_ι_apply]; rfl

theorem two_point (a b : Module.Dual ℂ V) (u v : V) :
    vacuum (field a u (field b v 1)) = a v := by
  rw [act b, contractLeft_one,zero_add,mul_one,act, map_add, map_mul, vacuum_zero, zero_mul,
    add_zero]
  change vacuum (contractLeft (Q := 0) a (CliffordAlgebra.ι 0 v)) = _
  rw [CliffordAlgebra.contractLeft_ι, AlgHom.commutes]
  rfl

theorem contract_charge (g : Module.End ℂ V) (a : Module.Dual ℂ V) (c : ℂ)
    (ha : ∀ v, a v = c * a (g v)) (w : Fock V) :
    ExteriorAlgebra.map g (contractLeft (Q := 0) a w) =
      c • contractLeft (Q := 0) a (ExteriorAlgebra.map g w) := by
  induction w using CliffordAlgebra.left_induction (0 : QuadraticForm ℂ V) with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, AlgHom.commutes,
      CliffordAlgebra.contractLeft_algebraMap,smul_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,smul_add,hx,hy]
  | ι_mul x v hx =>
    have hv : ExteriorAlgebra.map g (CliffordAlgebra.ι 0 v) = CliffordAlgebra.ι 0 (g v) :=
      map_apply_ι g v
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,hv,hx,map_mul,hv,contractLeft_ι_mul,
      smul_sub,smul_smul,ha v,mul_smul_comm]

theorem field_charge (g : Module.End ℂ V) (a : Module.Dual ℂ V) (v : V) (c : ℂ)
    (ha : ∀ z, a z = c * a (g z)) (hv : g v = c • v) (w : Fock V) :
    ExteriorAlgebra.map g (field a v w) = c • field a v (ExteriorAlgebra.map g w) := by
  rw [act,act,map_add,contract_charge g a c ha,map_mul,map_apply_ι,hv,map_smul,smul_mul_assoc,
    smul_add]

def sectors (z : ℂ) : Module.End ℂ (V × V) :=
  (z • LinearMap.fst ℂ V V).prod (z⁻¹ • LinearMap.snd ℂ V V)

def psi (a : Module.Dual ℂ V) (v : V) :=
  field (a.comp (LinearMap.fst ℂ V V)) (0,v)

def adjoint (b : Module.Dual ℂ V) (u : V) :=
  field (b.comp (LinearMap.snd ℂ V V)) (u,0)

theorem charges (a b : Module.Dual ℂ V) (u v : V) {z : ℂ} (hz : z ≠ 0) (w : Fock (V × V)) :
    let G := ExteriorAlgebra.map (sectors (V := V) z)
    G (psi a v w) = z⁻¹ • psi a v (G w) ∧ G (adjoint b u w) = z • adjoint b u (G w) := by
  constructor
  · apply field_charge
    · intro y
      change a y.1 = z⁻¹ * a (z • y.1)
      rw [map_smul, smul_eq_mul,inv_mul_cancel_left₀ hz]
    · change (z • (0:V),z⁻¹ • v) = (z⁻¹ • (0:V),z⁻¹ • v)
      rw [smul_zero,smul_zero]
  · apply field_charge
    · intro y
      change b y.2 = z * b (z⁻¹ • y.2)
      rw [map_smul, smul_eq_mul,mul_inv_cancel_left₀ hz]
    · change (z • u,z⁻¹ • (0:V)) = (z • u,z • (0:V))
      rw [smul_zero,smul_zero]

end
end Theory.ChargedExterior
