import FromAxioms.ModularAnalytic
import FromAxioms.VacuumAlgebra

/-!
# The bounded transform for the vacuum

The real closure of the Tomita pairs and the graph in the Hilbert
direct sum describe the same pairs. Thus the full vacuum KMS theorem
determines the same group as the functional calculus of the graph.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open VacuumAlgebra ImaginaryTime

theorem vacuum_link :
    Link M a a x y ↔ (x,y) ∈ ModularGraph.graph (vectors a M) := by
  let G := ModularGraph.graph (vectors a M)
  constructor
  · intro h
    refine h.induction (P:=fun z w => (z,w) ∈ G) ?_
      (fun T hT => ModularGraph.generator_mem (vectors a M) ⟨T,hT⟩)
    exact (ModularGraph.words (vectors a M)).isClosed_topologicalClosure.preimage
      (DoubleCommutant.flat (E:=H)).continuous
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let K := (graph M.toStarSubalgebra a a).comap L.symm.toLinearEquiv.toLinearMap
  have h : G ≤ K := by
    apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage L.symm.continuous)
    apply show ModularGraph.words (vectors a M) ≤ K from ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨c,T,rfl⟩
    exact twist_mem c (show vec (T.val a) (star T.val a) ∈ graph M.toStarSubalgebra a a
      from link a a (M:=M) T.property)
  exact fun hp => h hp

theorem vacuum_modular (ha : Standard M a) (x : H) :
    VacuumAlgebra.modular a M (C M a a x) (x-C M a a x) := by
  refine ⟨second M a a x,vacuum_link.mp (first_link M a a x),?_⟩
  rintro ⟨u,v⟩ hp
  have h : Link M a a u v := vacuum_link.mpr hp
  have e := congrArg (starRingEnd ℂ) (h.adjoint (second_link ha a x))
  rw [inner_conj_symm,inner_conj_symm] at e
  exact e.symm

theorem identify (ha : Standard M a) (F : Stone.Flow H)
    (h : ∀ x y, VacuumAlgebra.modular a M x y → Imaginary F x y) (t : ℝ) :
    (flow M a a).U t = F.U t :=
  ImaginaryTime.unique (implements ha ha)
    (show Implements F (C M a a) from fun x => h _ _ (vacuum_modular ha x)) t

end
end FromAxioms.RelativeGraph.Resolvent
