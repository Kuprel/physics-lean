import math.EuclideanWordHeat
import math.HamiltonianDictionary
import math.PositiveGenerator

/-!
# The physical Hamiltonian from a single imaginary-time step
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open HeatGenerator HamiltonianDictionary
open scoped InnerProductSpace

namespace Sample
variable {X E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : Sample X E} {N : Sample X K}
    (m : M.Cyclic) (n : N.Cyclic)

abbrev energy := H (heat m)

theorem self_adjoint : IsSelfAdjoint (energy m) := HeatGenerator.self_adjoint _

def time : Stone.Flow E := StoneConverse.evolutionOf (self_adjoint m)

theorem generates : Stone.generator (time m) = energy m := StoneConverse.generates _

theorem ground : (M.Ω,0) ∈ (energy m).graph :=
  invariant (heat m) M.heat_fixed

theorem stationary (t : ℝ) : (time m).U t M.Ω = M.Ω := by
  have g := ground m
  rw [← generates] at g
  obtain ⟨x,hx,hy⟩ := (Stone.generator (time m)).mem_graph_iff.mp g
  change x.val = M.Ω at hx
  change Stone.generator (time m) x = 0 at hy
  have k (s : ℝ) : HasDerivAt (fun u => (time m).U u M.Ω) 0 s := by
    simpa only [hx,hy,map_zero,smul_zero] using Stone.schrodinger (time m) x s
  exact (is_const_of_deriv_eq_zero (fun s => (k s).differentiableAt)
    (fun s => (k s).deriv) t 0).trans ((time m).zero _)

theorem nonnegative (x y : E) (p : (x,y) ∈ (energy m).graph) : 0 ≤ (⟪y,x⟫_ℂ).re := by
  have b : EuclideanDecay.decays (HeatGenerator.heat (heat m)) (Away 0) 0 := by
    intro v _
    refine ⟨‖v‖ * ‖v‖,fun s _ => ?_⟩
    rw [neg_zero,zero_mul,Real.exp_zero,mul_one]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (M.shrink s v) (norm_nonneg v)))
  have k := EuclideanDecay.form_bound _ (HeatGenerator.full _) b p (inner_zero_left _)
  rw [zero_mul] at k
  rw [← inner_conj_symm,Complex.conj_re]
  exact k

theorem positive_energy : TimeEdge.Positive (time m) := by
  unfold TimeEdge.Positive
  rw [generates]
  exact fun x => nonnegative m _ _ ((energy m).mem_graph x)

variable {U : E ≃ₗᵢ[ℂ] K}

theorem send (e : ∀ x, U (M.T x) = N.T (U x)) {x y : E} (h : (x,y) ∈ (energy m).graph) :
    (U x,U y) ∈ (energy n).graph := by
  obtain ⟨v,hx,hy⟩ := (energy m).mem_graph_iff.mp h
  change v.val = x at hx
  change energy m v = y at hy
  subst x y
  have p := ((U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    (x := (heat m).T 0 v.val)).comp_hasDerivWithinAt 0 (derivative (heat m) v)
  change HasDerivWithinAt (fun s => U (M.calculus (power s) v.val))
    (U (-energy m v)) halfLine 0 at p
  simp only [calculus_map e,map_neg] at p
  have a : HasDerivWithinAt (fun s => (heat n).T s (U v.val)) (-(U (energy m v)))
      halfLine 0 := p
  refine (energy n).mem_graph_iff.mpr ⟨⟨_,a.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (a.derivWithin HeatGenerator.unique)).trans (neg_neg _)

theorem transport (e : ∀ x, U (M.T x) = N.T (U x)) : Conjugates (energy m) (energy n) U := by
  have back (y : K) : U.symm (N.T y) = M.T (U.symm y) :=
    U.symm_apply_eq.mpr (by rw [e,U.apply_symm_apply])
  intro x y
  exact ⟨send m n e,fun a => by simpa using send n m back a⟩

theorem lift_time (e : ∀ x, U (M.T x) = N.T (U x)) :
    ∀ t x, U ((time m).U t x) = (time n).U t (U x) := by
  rw [iff_generator,generates,generates]
  exact transport m n e

end Sample

end
end Theory.EuclideanWord
