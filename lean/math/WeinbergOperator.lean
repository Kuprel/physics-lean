import math.WeinbergBound
import math.ChargedExterior

/-!
# An actual Weinberg operator on the exterior algebra

The lepton components are degree-one generators. The two weak
contractions commute with the spin action. The spin contraction is
symmetric on odd spinors and can be nonzero even for one flavour.
-/
namespace Theory.Weinberg
open Matrix ExteriorAlgebra ChargedExterior
noncomputable section

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Spin (V : Type*) := Fin 2 → V
abbrev Pair (V : Type*) := Fin 2 → Spin V
abbrev Scalar := Fin 2 → ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def act (U : Two) (x : Spin V) : Spin V := fun i => U i 0 • x 0 + U i 1 • x 1

def bind (L : Pair V) (H : Scalar) : Spin V := H 1 • L 0 - H 0 • L 1

def bracket (u v : Spin V) : Fock V := ι ℂ (u 0) * ι ℂ (v 1) - ι ℂ (u 1) * ι ℂ (v 0)

def vertex (L K : Pair V) (H : Scalar) := bracket (bind L H) (bind K H)

theorem exchange (u v : Spin V) : bracket u v = bracket v u := by
  unfold bracket
  have h := ι_add_mul_swap (R := ℂ) (u 0) (v 1)
  have k := ι_add_mul_swap (R := ℂ) (u 1) (v 0)
  rw [eq_neg_of_add_eq_zero_left h,eq_neg_of_add_eq_zero_left k]
  abel

theorem weak (U : Two) (L : Pair V) (H : Scalar) :
    bind (act U L) (act U H) = U.det • bind L H := by
  simp only [bind,act,det_fin_two,smul_eq_mul]
  module

theorem spin (S : Two) (L : Pair V) (H : Scalar) :
    bind (fun i => act S (L i)) H = act S (bind L H) := by
  funext i
  simp only [bind,act,Pi.sub_apply,Pi.smul_apply]
  module

theorem lorentz (S : Two) (u v : Spin V) :
    bracket (act S u) (act S v) = S.det • bracket u v := by
  simp only [bracket,act,det_fin_two,map_add,map_smul,mul_add,add_mul,
    smul_mul_assoc,mul_smul_comm]
  module

theorem opposite (z : ℂ) (hz : z ≠ 0) (L : Pair V) (H : Scalar) :
    bind (z⁻¹ • L) (z • H) = bind L H := by
  simp only [bind,Pi.smul_apply,smul_eq_mul,smul_smul,mul_right_comm z _ z⁻¹,
    mul_inv_cancel₀ hz,one_mul]

/-- SL(2,C) on spin indices, SU(2) on weak indices and opposite
hypercharge characters on leptons and the doublet. Colour is trivial. -/
theorem invariant (U S : Two) (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hS : S.det = 1) (z : ℂ) (hz : z ≠ 0) (L K : Pair V) (H : Scalar) :
    vertex (z⁻¹ • act U (fun i => act S (L i)))
      (z⁻¹ • act U (fun i => act S (K i))) (z • act U H) = vertex L K H := by
  have e := (mem_specialUnitaryGroup_iff.mp hU).2
  rw [vertex,opposite z hz,opposite z hz,weak,weak,e,one_smul,one_smul,spin,spin,
    lorentz,hS,one_smul]
  rfl

theorem lepton_character (z : ℂ) (L K : Pair V) (H : Scalar) :
    vertex (z • L) (z • K) H = z^2 • vertex L K H := by
  have e (A : Pair V) : bind (z • A) H = z • bind A H := by
    simp only [bind,Pi.smul_apply]
    module
  simp only [vertex,e,bracket,Pi.smul_apply,map_smul,smul_mul_assoc,mul_smul_comm]
  module

theorem aligned (L K : Pair V) (r : ℂ) :
    vertex L K ![0,r] = r^2 • bracket (L 0) (K 0) := by
  simp only [vertex,bind,cons_val_zero,cons_val_one,zero_smul,sub_zero,bracket,Pi.smul_apply,
    map_smul,smul_mul_assoc,mul_smul_comm]
  module

private theorem generators : ι ℂ ((1,0) : ℂ × ℂ) * ι ℂ ((0,1) : ℂ × ℂ) ≠ 0 := by
  let f := LinearMap.fst ℂ ℂ ℂ
  intro h
  have e := congrArg (CliffordAlgebra.contractLeft (Q := 0) f) h
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι 0 (1,0) *
      CliffordAlgebra.ι 0 (0,1)) = CliffordAlgebra.contractLeft (Q := 0) f 0 at e
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,map_zero] at e
  simp [f] at e

theorem nonzero : ∃ (L : Pair (ℂ × ℂ)) (H : Scalar),
    vertex L L H ≠ 0 ∧ vertex (Complex.I • L) (Complex.I • L) H ≠ vertex L L H := by
  let L : Pair (ℂ × ℂ) := ![![(1,0),(0,1)],0]
  have n : vertex L L ![0,1] ≠ 0 := by
    rw [aligned,one_pow,one_smul]
    change ι ℂ ((1,0) : ℂ × ℂ) * ι ℂ (0,1) - ι ℂ (0,1) * ι ℂ (1,0) ≠ 0
    rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℂ) (0,1) (1,0)),
      sub_neg_eq_add,← two_smul ℂ]
    exact smul_ne_zero (two_ne_zero' ℂ) generators
  refine ⟨L,![0,1],n,?_⟩
  rw [lepton_character,Complex.I_sq,neg_one_smul]
  intro e
  apply n
  exact (smul_eq_zero.mp (show (2:ℂ) • vertex L L ![0,1] = 0 by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp e)).resolve_left (two_ne_zero' ℂ)

end
end Theory.Weinberg
