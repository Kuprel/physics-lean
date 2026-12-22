import math.SliceInsertion
import math.ChainTube

/-!
# Chains of sharp insertions

An absent label gives exactly zero separation. In particular the first
insertion need not be preceded by heat evolution. The estimates below
are independent of all labels and of the length of every heat interval.
-/
namespace Theory.SliceChain
open SliceInsertion (Ball)

open BulkDistribution (Test)

open TwoTimeLimit (height height_pos height_ge)
open FiniteTube (axis)

open Filter Topology
noncomputable section
variable {ι : Type} {t R : ℝ}

abbrev Letter (ι : Type) := Option ι × Test
abbrev Word (ι : Type) := List (Letter ι)

def fill {E : Type} [Zero E] (x : ι → E) : Option ι → E
  | none => 0
  | some i => x i

theorem nonneg {s : ι → ℝ} (p : ∀ i, 0 ≤ s i) (i : Option ι) : 0 ≤ fill s i := by
  cases i with
  | none => exact le_rfl
  | some i => exact p i

def Sized (R : ℝ) (w : Word ι) := ∀ a ∈ w, Ball R a.2

theorem sized_cons {a : Letter ι} {w : Word ι} (h : Sized R (a::w)) :
    Ball R a.2 ∧ Sized R w :=
  ⟨h a (List.mem_cons_self ..), fun b p => h b (List.mem_cons_of_mem _ p)⟩

end
end Theory.SliceChain
