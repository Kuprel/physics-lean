import FromAxioms.NullPolarization

/-!
# Mixed matrix elements of the modular Hamiltonian

The coefficient of a coherent overlap and the Weyl characteristic
function have the same factor. Keep this factor complex until the
last step, to include interference between arbitrary phases.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

open FromAxioms.NullStress.Core
variable (v w : Core) (C : Cut) (B : Region) (m t : ℝ)

def energy (v w : Core) (C : Cut) (B : Region) (t : ℝ) :=
  I * deriv (v.coefficient w C (B.moveBy C t)) 0

theorem energy_mix :
    energy v w C B t = combine (energy (sumLabel v w) (sumLabel v w) C B t)
      (energy (diffLabel v w) (diffLabel v w) C B t)
      (energy (both v w) (both v w) C B t) := by
  have ha := (coefficient_diff C B t (sumLabel v w) (sumLabel v w)).hasDerivAt
  have hb := (coefficient_diff C B t (diffLabel v w) (diffLabel v w)).hasDerivAt
  have hd := (coefficient_diff C B t (both v w) (both v w)).hasDerivAt
  have j := ((ha.sub hb).add (((hd.sub ha).sub hb).const_mul I)).div_const 4
  unfold energy
  rw [funext (coefficient_mix v w C (B.moveBy C t))]
  unfold combine
  try simp only [Pi.sub_def,Pi.add_def] at j
  rw [j.deriv]
  ring

def matrix (x y : Space C) (B : Region) (m t s : ℝ) :=
  ⟪x,(B.motion C m).about t s y⟫_ℂ

theorem matrix_deriv :
    HasDerivAt (matrix C (state C v) (state C w) B m t)
      (⟪state C v,state C w⟫_ℂ * deriv (v.coefficient w C (B.moveBy C t)) 0) 0 := by
  have a := coefficient_diff C B t v w
  have d := ((a.hasDerivAt.sub_const (v.coefficient w C (B.moveBy C t) 0)).cexp).const_mul
    ⟪state C v,state C w⟫_ℂ
  simp only [sub_self,exp_zero,one_mul] at d
  unfold matrix
  simp only [v.flow_matrix w C B m t]
  exact d

theorem diagonal_energy {ℏ : ℝ} (h : 0 < ℏ) (z : ℂ) (A : ℝ) :
    energy v v C (Disk.region z A) t =
      ↑(NullStress.right (state C v) ℏ m z A t - NullStress.left (state C v) ℏ m z A t) := by
  have n : ⟪state C v,state C v⟫_ℂ = 1 := by
    rw [state,inner_self_eq_norm_sq_to_K,C.coherent_norm]
    simp
  have d := (matrix_deriv v v C (Disk.region z A) m t).deriv
  rw [n,one_mul] at d
  rw [v.charge_identity C h m z A t,energy,← d]
  rfl

include m in
theorem mixed_profile {ℏ : ℝ} (h : 0 < ℏ) (z : ℂ) (A : ℝ) (c : ℂ) :
    Profile C ℏ z A t (fun a b =>
      (c * (linearSymbol a (label C v) (label C w) *
        linearSymbol b (label C v) (label C w))).re)
      (c * energy v w C (Disk.region z A) t).re := by
  simp only [kernel_mix v w C,energy_mix v w C,diagonal_energy _ C m t h z A]
  exact (coherent (sumLabel v w) C ℏ m z A t).combine_real
    (coherent (diffLabel v w) C ℏ m z A t) (coherent (both v w) C ℏ m z A t) c

end LinearDomain

end
end FromAxioms.NullStress
