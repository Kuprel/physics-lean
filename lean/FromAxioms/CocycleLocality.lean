import FromAxioms.CutStateInvariance
import FromAxioms.TranslatedPreparation

/-!
# Locality and comparison for complementary unitaries

Use the relative graph of M to compute entropy on M'. An operation
in M leaves this entropy invariant. The data processing inequalities
for the two purified states are consequences of graph inclusion.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open scoped InnerProductSpace ClosedSubmodule
open CutEntropy MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {x a : H} {U V : UnitaryOp H}

def relative (M : VonNeumannAlgebra H) (a x : H) :=
  ∫ r, density M.toStarSubalgebra a x r ∂spectralMeasure

theorem relative_anti (h : M ≤ N)
    (i : Integrable (density M.toStarSubalgebra a x) spectralMeasure)
    (j : Integrable (density N.toStarSubalgebra a x) spectralMeasure) :
    relative N a x ≤ relative M a x := by
  apply integral_mono j i
  intro r
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ r.property.le
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact projected_mono (graph_mono (M:=M.toStarSubalgebra) (N:=N.toStarSubalgebra) h) _

def actsIn (U : UnitaryOp H) (M : VonNeumannAlgebra H) : Prop :=
  U.toContinuousLinearEquiv.toContinuousLinearMap ∈ M

theorem actsIn.commutes (u : actsIn U M.commutant) (v : actsIn V M) :
    Function.Commute U V := by
  intro y
  exact (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp u _ v) y).symm

theorem actsIn.same (u : actsIn U M.commutant) (x : H) : Same M (U x) x := by
  intro T hT
  have e : T (U x) = U (T x) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp u T hT) x
  rw [e,LinearIsometryEquiv.norm_map]

theorem actsIn.preserve (u : actsIn U M) (cyc : Cyclic M.toStarSubalgebra a) (x : H) :
    relative M a (U x) = relative M a x := by
  have t : actsIn U M.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact u
  unfold relative
  exact integral_congr_ae (.of_forall ((t.same x).density_eq cyc))

theorem actsIn.future {A : Motion H} (b : A.Backward M)
    (u : actsIn U M.commutant) (v : actsIn V M) (t : ℝ) (ht : 0 ≤ t) :
    Function.Commute (shift (A.Z t) U) V := by
  let T := A.move V.toContinuousLinearEquiv.toContinuousLinearMap (-t)
  have m : T ∈ M := b _ v (-t) (neg_nonpos.mpr ht)
  have e (y : H) : T (U y) = U (T y) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp u T m) y
  have f (y : H) : U.symm (T y) = T (U.symm y) := by
    rw [LinearIsometryEquiv.symm_apply_eq,← e,LinearIsometryEquiv.apply_symm_apply]
  have z (y : H) : (A.Z t).symm y = A.Z (-t) y := by
    rw [LinearIsometryEquiv.symm_apply_eq,A.group,add_neg_cancel,A.origin]
  have move (y : H) : T y = A.Z (-t) (V (A.Z t y)) := by
    unfold T
    rw [Motion.move_apply,neg_neg]
    rfl
  intro y
  have q := f (A.Z (-t) y)
  rw [move,move,A.group,add_neg_cancel,A.origin] at q
  rw [shift,shift,z,z,q,A.group,add_neg_cancel,A.origin]

end
end FromAxioms.RelativeGraph
