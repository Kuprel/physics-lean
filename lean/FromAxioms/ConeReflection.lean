import FromAxioms.TransportEntropy

/-!
# Finiteness on the other side for a cone representative

Modular conjugation fixes the vacuum and the cone representative.
Transport graph trials by this reflection. Only the forward inclusion
into the commutant and the metric properties of the conjugation enter.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy Real
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a x : H}

structure Reflection (M : VonNeumannAlgebra H) (a x : H) where
  J : H → H
  isometry : Isometry J
  zero : J 0 = 0
  vacuum : J a = a
  fixed : J x = x
  swap : ∀ T ∈ M, ∃ B ∈ M.commutant,
    (∀ y, J (T y) = B (J y)) ∧ ∀ y, J (star T y) = star B (J y)

theorem Reflection.transfer (j : Reflection M a x) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (cyc : Cyclic M.commutant.toStarSubalgebra a) (i : FiniteAt M a x) :
    FiniteAt M.commutant a x := by
  refine i.of_le ha cyc hx fun r => ?_
  have b : residual M.commutant.toStarSubalgebra a x r ≤ residual M.toStarSubalgebra a x r := by
    by_contra! e
    obtain ⟨T,ht⟩ := approx_loss (sub_pos.mpr e) M.toStarSubalgebra a x r
    obtain ⟨B,hB,u,v⟩ := j.swap _ T.property
    have q : loss B a x r = loss T.val a x r := by
      have e₁ := j.isometry.dist_eq x (T.val a)
      have e₂ := j.isometry.dist_eq (star T.val x) 0
      rw [u,j.vacuum,j.fixed,dist_eq_norm,dist_eq_norm] at e₁
      rw [v,j.fixed,j.zero,dist_zero_right,dist_zero_right] at e₂
      rw [loss,loss,e₁,e₂]
    have m := minimal (a:=a) (x:=x) (r:=r) (⟨B,hB⟩ : M.commutant.toStarSubalgebra)
    change _ ≤ loss B a x r at m
    linarith only [ht,m,q]
  rw [res_identity hx,res_identity hx,add_le_add_iff_left] at b
  exact le_of_mul_le_mul_left b r.property

end
end FromAxioms.RelativeGraph
