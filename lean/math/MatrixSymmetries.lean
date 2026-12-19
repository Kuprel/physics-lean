import math.FaceControls
import math.ControlComposition

/-!
# Unitary changes and the transpose coset

A monoid of symmetries of the normalized density matrices containing
all unitary conjugations has only two possibilities. At any dimension
where it contains a second kind of change it contains all symmetries.
-/
namespace Theory.MatrixSymmetries
noncomputable section
open QuantumOperations ModelOperations MatrixBasis RegisterExtension
open Matrix UnitaryActions KadisonWigner

variable {n : ℕ} {O : Operations (Space n)} {g : Module.End ℝ (Space n)}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem maximal (states : O.states = (family n).states) :
    O.changes ≤ (unrestricted n).changes := by
  intro f hf
  have onto := O.onto f hf
  rw [states] at onto
  exact onto

/-- Classification on the real Hermitian span, including all
unnormalized inputs. -/
theorem forms (hg : g ∈ (unrestricted n).changes) :
    g ∈ (family n).changes ∨ ∃ U : M, Uᴴ * U = 1 ∧ g = turn U * transposeMap n := by
  let b := LinearEquiv.ofBijective g (bijective_on_span (unrestricted n) (states_span n) hg)
  obtain ⟨s,U,hu,e⟩ := classify b hg
  cases s
  · exact Or.inl ⟨U,hu,LinearMap.ext fun x => Subtype.ext (e x)⟩
  · exact Or.inr ⟨U,hu,LinearMap.ext fun x => Subtype.ext (e x)⟩

theorem transpose_of_extra (states : O.states = (family n).states)
    (all : (family n).changes ≤ O.changes) (hg : g ∈ O.changes)
    (extra : g ∉ (family n).changes) : transposeMap n ∈ O.changes := by
  obtain ⟨U,hu,e⟩ := (forms (maximal states hg)).resolve_left extra
  have back : turn Uᴴ ∈ (family n).changes := ⟨_,adj_unitary hu,rfl⟩
  have eq : turn Uᴴ * g = transposeMap n := by
    rw [e]
    exact LinearMap.ext fun x => PerfectReadout.undo hu (transposeMap n x)
  exact eq ▸ O.changes.mul_mem (all back) hg

theorem all_of_transpose (states : O.states = (family n).states)
    (all : (family n).changes ≤ O.changes) (flip : transposeMap n ∈ O.changes) :
    O.changes = (unrestricted n).changes := by
  apply le_antisymm (maximal states)
  intro f hf
  rcases forms hf with h|⟨U,hu,rfl⟩
  · exact all h
  · exact O.changes.mul_mem (all ⟨_,hu,rfl⟩) flip

theorem dichotomy (states : O.states = (family n).states)
    (all : (family n).changes ≤ O.changes) :
    O.changes = (family n).changes ∨ O.changes = (unrestricted n).changes := by
  by_cases flip : transposeMap n ∈ O.changes
  · exact Or.inr (all_of_transpose states all flip)
  refine Or.inl (le_antisymm (fun g hg => ?_) all)
  by_contra h
  exact flip (transpose_of_extra states all hg h)

theorem one_level : (unrestricted 1).changes = (family 1).changes := by
  refine le_antisymm ?_ (maximal (O := family 1) rfl)
  have e : transposeMap 1 = 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change x.valᵀ = x.val
    ext i j
    rw [transpose_apply,Subsingleton.elim i j]
  intro f hf
  rcases forms hf with h|⟨U,hu,rfl⟩
  · exact h
  rw [e,mul_one]
  exact ⟨_,hu,rfl⟩

end
end Theory.MatrixSymmetries
