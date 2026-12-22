import math.ModularLocality
import math.VacuumPowers
import math.LocalModularActions

namespace Theory.NullPatch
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

end
end Theory.NullPatch
