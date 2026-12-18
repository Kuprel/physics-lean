import CheckFaces
import math.WilsonTurning

/-!
# Stable cancellation in the adjoint representation

A vector fixed by the whole image commutes with the Lie algebra.
The strictly positive adjoint Casimir then forces the vector to vanish.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Blocking
open YM

variable {G : Gauge}

open WilsonWalk
open scoped Matrix.Norms.Frobenius

def rotate (G : Gauge) (u : G.El) : G.Color →ₗᵢ[ℝ] G.Color :=
  ⟨G.adjoint u,G.norm_adjoint u⟩

theorem rotate_cont (G : Gauge) :
    Continuous (fun p : G.El × G.Color => rotate G p.1 p.2) := by
  have a := G.continuous_mat.comp (continuous_fst (Y := G.Color))
  have b := G.colorMat.continuous_of_finiteDimensional.comp (continuous_snd (X := G.El))
  exact G.projectColor.continuous_of_finiteDimensional.comp ((a.mul b).mul a.star)

theorem curve_fixed (s : G.Simple) (v : G.Color)
    (h : ∀ x : G.Color, G.adjoint (G.lieExp x) v = v) : v = 0 := by
  have comm (y : G.Color) :
      G.colorMat v * G.mat (G.lieExp y) = G.mat (G.lieExp y) * G.colorMat v := by
    let u := G.lieExp y
    calc
      _ = G.colorMat (G.adjoint u v) * G.mat u := by rw [show G.adjoint u v = v from h y]
      _ = _ := by rw [G.mat_adjoint,Gauge.conjugate,mul_assoc,G.mat_star_mul,mul_one]
  have central : G.ad v = 0 := by
    apply LinearMap.ext
    intro x
    let f (t : ℝ) := G.mat (G.lieExp (t • x))
    have d : HasDerivAt f (G.colorMat x) 0 := by
      unfold f
      simp_rw [G.mat_lieExp,map_smul]
      simpa using! hasDerivAt_exp_smul_const (G.colorMat x) (0 : ℝ)
    have eq : (fun t => G.colorMat v * f t) = fun t => f t * G.colorMat v :=
      funext fun t => comm (t • x)
    have q := d.const_mul (G.colorMat v)
    rw [eq] at q
    apply G.colorMat_injective
    rw [G.colorMat_ad,LinearMap.zero_apply,map_zero,sub_eq_zero]
    exact q.unique (d.mul_const (G.colorMat v))
  have j := Gauge.trace_adjoint s v v
  rw [central,zero_mul,map_zero,neg_zero,real_inner_self_eq_norm_sq] at j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp j.symm).resolve_left (Gauge.casimir_pos s).ne'))

theorem adjoint_fixed (s : G.Simple) (v : G.Color) (h : ∀ u : G.El, G.adjoint u v = v) :
    v = 0 := curve_fixed s v (fun x => h (G.lieExp x))

theorem adjoint_turns (s : G.Simple) :
    ∃ k : ℕ, 0 < k ∧ ∃ H : Fin k → G.El, ∃ δ : C(Fin k → G.El,ℝ),
      0 < δ H ∧ (∀ P, δ P ∈ Icc 0 1) ∧
        ∀ P (v : G.Color), ∃ i, ‖v+G.adjoint (P i) v‖ ≤ (2-2*δ P)*‖v‖ :=
  turning_penalty (rotate G) (rotate_cont G) (adjoint_fixed s)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.rotate_cont
#print axioms WilsonPublicCheck.Blocking.curve_fixed
#print axioms WilsonPublicCheck.Blocking.adjoint_fixed
#print axioms WilsonPublicCheck.Blocking.adjoint_turns
