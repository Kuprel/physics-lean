import FromAxioms.PatchCuts
import FromAxioms.WedgeDynamics
import FromAxioms.RegularCocycles

/-!
# The middle boost preserves both patch algebras

Conjugate product Weyl operators, then pass to their double commutant.
This verifies the vacuum modular invariance used in entropy transport.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeTest WedgeBoost WedgeCorrelation WeylVacuum CutEntropy RelativeGraph
open scoped InnerProductSpace ClosedSubmodule

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

theorem boost_inverse (s : ℝ) : ((boost V R P).U s).symm = (boost V R P).U (-s) := by
  ext x
  rw [LinearIsometryEquiv.symm_apply_eq,← Stone.Flow.add,add_neg_cancel,Stone.Flow.zero]

theorem covariant (s : ℝ) (f : Test × Test) :
    ((boost V R P).U s).conjStarAlgEquiv (W V R P f) =
      W V R P (act (rapidity s) f.1,act (rapidity s) f.2) := by
  refine P.ext fun x y => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,boost_inverse,boost_pair,action,
    boost_pair,WedgeDynamics.covariance,WedgeDynamics.covariance,
    WedgeDynamics.undo,WedgeDynamics.undo,action]

theorem preserves_left (s : ℝ) :
    carries ((boost V R P).U s) (right V R P).commutant (right V R P).commutant := by
  intro B hb
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro A ha
  apply Eq.symm
  apply ((VacuumAlgebra.mem (generators V R P)).mp ha) _
  rintro _ ⟨f,rfl⟩
  let g := (act (rapidity (-s)) f.1,act (rapidity (-s)) f.2)
  have e : ((boost V R P).U s).conjStarAlgEquiv (W V R P g) = W V R P f := by
    rw [covariant]
    simp [g,← act_add,rapidity]
  rw [← e,← map_mul,← map_mul]
  exact congrArg _ (VonNeumannAlgebra.mem_commutant_iff.mp hb _
    (VacuumAlgebra.gen (generators V R P) g))

theorem inclusion : Inclusion (motion V R P) (left V R P) (P.pair V.Ω R.Ω) := by
  have a (s : ℝ) : (motion V R P).M s = (boost (NullWedge.shifted V 0) R P).U s := by
    ext z
    rw [boost_at,Motion.at_zero]
  have b (s : ℝ) : carries ((motion V R P).M s) (left V R P 0) (left V R P 0) := by
    rw [a]
    exact preserves_left (NullWedge.shifted V 0) R P s
  refine ⟨norm_vacuum V R P,growing V R P,cyclic V R P,opposite V R P,backwards V R P 0,
    fun s => ?_,b,fun s => carries.complement ?_⟩
  · change (boost V R P).U s _ = _
    rw [boost_pair,WedgeGroup.fixed,WedgeGroup.fixed]
  change carries ((boost V R P).U s).symm _ _
  rw [boost_inverse]
  exact b (-s)

end
end FromAxioms.NullPatch
