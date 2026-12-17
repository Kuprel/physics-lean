import FromAxioms.ModularLocality
import FromAxioms.VacuumPowers
import FromAxioms.LocalModularActions

/-!
# The two local actions at a standard vector

Changing columns on the commutant side makes the middle two factors
cancel. What remains is the vacuum boost acting on the chosen state.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open CutEntropy

def actions {N : ℝ → VonNeumannAlgebra H} {A : Motion H} {t : ℝ}
    (ha : Standard (N t) a) (hx : Standard (N t) x)
    (vac : ∀ s, (flow (N t).commutant a a).U s = A.about t s) :
    LocalActions A N a x t where
  U s := change (N t).commutant x x a s
  V s := change (N t) x x a (-s)
  localU s := local_change hx.swap hx.swap ha.swap _
  localV s := local_change hx hx ha _
  right s := by
    rw [action,fixed hx.swap,opposite ha hx,neg_neg]
  left s := by
    change change (N t) x x a (-s) x = (flow (N t).commutant a x).U s x
    rw [action,fixed hx,opposite hx ha]
  product s := by
    rw [same_column hx.swap ha.swap hx.swap ha.swap,action,action,fixed hx,
      opposite hx ha,neg_neg,← Stone.Flow.add,add_neg_cancel,Stone.Flow.zero,vac]

end
end FromAxioms.RelativeGraph.Resolvent

namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum RelativeGraph
open scoped InnerProductSpace

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

theorem standard (t : ℝ) :
    Resolvent.Standard (left V R P t) (P.pair V.Ω R.Ω) :=
  ⟨cyclic V R P t,opposite V R P t⟩

theorem vacuum_powers (t s : ℝ) :
    (Resolvent.flow (left V R P t).commutant (P.pair V.Ω R.Ω) (P.pair V.Ω R.Ω)).U s =
      (motion V R P).about t s := by
  have h := (standard V R P t).swap
  rw [left,VonNeumannAlgebra.commutant_commutant] at h ⊢
  exact (Resolvent.identify h (boost (NullWedge.shifted V t) R P)
    (fun _ _ => (identity (NullWedge.shifted V t) R P _ _).mp) s).trans
    (LinearIsometryEquiv.ext (boost_at V R P t s))

def faithful_actions (t : ℝ) (x : E) (h : Resolvent.Standard (left V R P t) x) :
    LocalActions (motion V R P) (left V R P) (P.pair V.Ω R.Ω) x t :=
  Resolvent.actions (standard V R P t) h (vacuum_powers V R P t)

end
end FromAxioms.NullPatch
