import math.ChannelReadings
import math.CollisionCell
import physics.Axioms

/-! # Long range channels and collisions

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
open Theory.StaticExperiments

namespace Theory
noncomputable section
open Axioms PhysicalConsequences PhysicalInputs Forces QEDScattering
  Filter Set Topology Matrix

variable {P S ι : Type*} {T : StaticTest P S} {g : ι → ℝ} {meet : ι → ι → Prop}

-- A42 Isolation of an interaction by screening
/-- Isolation of the proposed channel. Admissible screens can
approximate its calibrated response using finitely many species at each
large separation. Neither a perfect screen nor a finite species universe
is required. -/
def Axioms.A42 (T : StaticTest P S) (g : ι → ℝ) : Prop :=
  ∀ᶠ r in atTop, ∃ (s : Finset ι) (k : ι → ℝ),
    (∑ i ∈ s, g i * k i) ∈ closure ((fun b => T.screened T.pair b r) ''
      {b | T.admissible T.pair b r})

open ChannelReadings

/-- A43. Two descriptions of a deflection give a single differential
response. Only the contrast needs a limit. -/
def Axioms.A43 (g : ι → ℝ) (meet : ι → ι → Prop)
    (p : Bool → ι × ι → ℝ → ℝ) : Prop :=
  ∀ i j, meet i j → Contrast (g i) (g j) (p false (i,j)) (p true (i,j))
end
end Theory
end

section
namespace Theory
noncomputable section
open Axioms PhysicalConsequences ChannelReadings Filter Set Topology
variable {ι : Type*} {meet : ι → ι → Prop}

open CollisionCell

/-- A44. Nonzero transfers use available collision links. -/
def Axioms.A44 (meet : ι → ι → Prop) (cell : ι → Set (Reading ι)) : Prop :=
  ∀ a, ∀ x ∈ cell a, x.run.allowed meet

/-- A45. The final cell reading matches the net transfer. -/
def Axioms.A45 (cell : ι → Set (Reading ι)) : Prop :=
  ∀ a, ∀ x ∈ cell a, x.final = x.run.out a

/-- A46. Attainable profiles approach a common equilibrium. -/
def Axioms.A46 (cell : ι → Set (Reading ι)) : Prop :=
  ∃ v : ι → ℝ, ∀ a, ∀ ε : ℝ, 0 < ε → ∃ x ∈ cell a,
  ∀ s : Finset ι, ∑ i ∈ s, |x.final i - v i| < ε

/-- A closed collision cell. The family of attainable records
depends on the species receiving the unit impulse. Only recorded
nonzero transfers need a deflection test. The profile is common to all
inputs but neither a common time nor a finite species list is required. -/
structure Axioms.ClosedCell (meet : ι → ι → Prop)
    (cell : ι → Set (Reading ι)) : Prop where
  exchange : Axioms.A44 meet cell
  balance : Axioms.A45 cell
  relaxation : Axioms.A46 cell
end
end Theory
end
