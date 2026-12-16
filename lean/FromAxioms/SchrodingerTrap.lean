import FromAxioms.TrapResolvent
import FromAxioms.ConfinedOrbitals

/-!
# A confining Schrödinger form has a complete spin-orbital expansion

Start with a densely defined closed nonnegative form on L²(ℝ³).
Its domain D has the graph inner product, the sum of the L² inner product,
kinetic form and potential form. The weak Hamiltonian equation for f and g
is tested against every vector in D. The inverse of 1+H is constructed
using the adjoint of the inclusion, then proved compact.
-/
namespace FromAxioms.LocalAverages
open MeasureTheory ContinuousLinearMap ConfinedOrbitals
open scoped InnerProductSpace
noncomputable section

structure SchrodingerForm (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (V : X → ℝ) where
  j : D →L[ℂ] Wave
  inclusion : Function.Injective j
  dense : DenseRange j
  finite : ∀ f, Integrable (pot V (j f))
  norm_eq : ∀ f, ∃ d : X →L[ℝ] Wave,
    (∀ h : X, HasDerivAt (fun t : ℝ => shift (t • h) (j f)) (d h) 0) ∧
    ‖f‖^2 = ‖j f‖^2 + kin d + ∫ x, pot V (j f) x

namespace SchrodingerForm
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {V : X → ℝ} (A : SchrodingerForm D V)

theorem inj : Function.Injective (adjoint A.j) := by
  intro x y e
  have he : (fun z => ⟪z,x⟫_ℂ) = (fun z => ⟪z,y⟫_ℂ) := by
    refine A.dense.equalizer (by fun_prop) (by fun_prop) ?_
    funext v
    simp only [Function.comp_apply,← adjoint_inner_right,e]
  have hz : ⟪x-y,x-y⟫_ℂ = 0 := by rw [inner_sub_right, congrFun he (x-y),sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

set_option maxHeartbeats 800000 in
def inverse (A : SchrodingerForm D V) : Resolvent V where
  R := A.j.comp (adjoint A.j)
  injective := A.inclusion.comp A.inj
  domain u := A.finite (adjoint A.j u)
  form u := by
    obtain ⟨d,hd,he⟩ := A.norm_eq (adjoint A.j u)
    simp only [ContinuousLinearMap.comp_apply]
    refine ⟨d,hd,?_⟩
    rw [← adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    rw [← he, Complex.ofReal_pow]
    rfl

/-- Weak equation H f = g. The form inner product includes the shift by 1. -/
def Hamiltonian (A : SchrodingerForm D V) (f g : Wave) := ∃ u, A.j u = f ∧ ∀ v : D,
    ⟪v,u⟫_ℂ - ⟪A.j v,f⟫_ℂ = ⟪A.j v,g⟫_ℂ

theorem equation (f g : Wave) :
    Hamiltonian A f g ↔ Resolvent.R (inverse A) (g + f) = f := by
  constructor
  · rintro ⟨u,hu,h⟩
    have he (v : D) : ⟪v,u - adjoint A.j (g+f)⟫_ℂ = 0 := by
      rw [inner_sub_right,adjoint_inner_right,inner_add_right,sub_eq_zero,
        ← sub_eq_iff_eq_add, h]
    have eq := sub_eq_zero.mp (inner_self_eq_zero.mp (he (u-adjoint A.j (g+f))))
    change A.j (adjoint A.j (g+f)) = f
    rwa [← eq]
  · intro hf
    refine ⟨adjoint A.j (g+f),hf,fun v => ?_⟩
    rw [adjoint_inner_right,inner_add_right,add_sub_cancel_right]

def trap (A : SchrodingerForm D V) (hv : ∀ x, 0 ≤ V x) (grow : Confines V) : Trap Wave where
  shift := -1
  R := Resolvent.R (inverse A)
  compact := LocalAverages.compact (inverse A) hv grow
  symmetric := Resolvent.symmetric (inverse A)
  injective := Resolvent.injective (inverse A)

theorem spin_spectrum (hv : ∀ x, 0 ≤ V x) (grow : Confines V)
    (a : Trap.Index (trap A hv grow) × Fin 2) (s : Fin 2) :
    Hamiltonian A (Trap.spinBasis (trap A hv grow) a s)
      ((Trap.energy (trap A hv grow) a.1 : ℂ) • Trap.spinBasis (trap A hv grow) a s) := by
  rw [equation]
  have h := Trap.spin_eigen (trap A hv grow) a s
  rw [Trap.graph,show Trap.shift (trap A hv grow) = -1 by rfl, Complex.ofReal_neg,
    Complex.ofReal_one,neg_smul,one_smul,sub_neg_eq_add] at h
  exact h
end SchrodingerForm
end
end FromAxioms.LocalAverages
