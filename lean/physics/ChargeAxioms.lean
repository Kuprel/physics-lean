import math.FamilyReadings
import physics.Axioms

/-! # The measured particle family

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Charges ChiralCharges Axioms

open FamilyReadings

/-- A139. Every measured multiplet has a colour state. -/
def Axioms.A139 (l : List Kind) : Prop :=
  ∀ k ∈ l, 0 < k.colours

/-- A140. Every measured multiplet has a weak component. -/
def Axioms.A140 (l : List Kind) : Prop :=
  ∀ k ∈ l, 0 < k.partners

/-- A141. Each multiplet has one of the two handedness signs. -/
def Axioms.A141 (l : List Kind) : Prop :=
  ∀ k ∈ l, k.hand = 1 ∨ k.hand = -1

/-- A142. The magnitude of each measured third component is at most one half. -/
def Axioms.A142 (l : List Kind) : Prop :=
  ∀ k ∈ l, ∀ i < k.partners, |third k i| ≤ 1 / 2

/-- A143. Weak transitions occur only in left-handed multiplets. -/
def Axioms.A143 (l : List Kind) : Prop :=
  ∀ k ∈ l, responds k → k.hand = 1

/-- A144. The family has fifteen measured states. -/
def Axioms.A144 (l : List Kind) : Prop :=
  (scan l).length = 15

/-- A145. One left-handed weak multiplet is colourless. -/
def Axioms.A145 (l : List Kind) : Prop :=
  (colourless (transitions (leftKinds l))).length = 1

/-- A146. The two scans pair up to a possible unmatched upper colourless state. -/
def Axioms.A146 (l : List Kind) : Prop :=
  (scan (leftKinds l)).Perm (scan (rightKinds l)) ∨
  ∃ k ∈ leftKinds l, k.colours = 1 ∧ responds k ∧
    (scan (leftKinds l)).Perm (upper k :: scan (rightKinds l))

/-- A147. There is no removable opposite-handed singlet pair. -/
def Axioms.A147 (l : List Kind) : Prop :=
  Minimal l

/-- Measurements on one minimal chiral family. -/
structure Axioms.FamilyScan (l : List Kind) : Prop where
  colours : Axioms.A139 l
  partners : Axioms.A140 l
  hand : Axioms.A141 l
  bound : Axioms.A142 l
  weak : Axioms.A143 l
  total : Axioms.A144 l
  uncoloured : Axioms.A145 l
  flips : Axioms.A146 l
  minimal : Axioms.A147 l

namespace Axioms.FamilyScan
variable {l : List Kind}

theorem toMeasurements (h : FamilyScan l) : Measurements l :=
  ⟨fun k hk => ⟨h.colours k hk,h.partners k hk,h.hand k hk⟩,
    h.bound,h.weak,h.total,h.uncoloured,h.flips⟩

theorem of_measurements (m : Measurements l) (h : Minimal l) : FamilyScan l :=
  ⟨fun k hk => (m.valid k hk).1,fun k hk => (m.valid k hk).2.1,
    fun k hk => (m.valid k hk).2.2,m.bound,m.weak,m.total,m.uncoloured,m.flips,h⟩

end Axioms.FamilyScan
end
end Theory
end
