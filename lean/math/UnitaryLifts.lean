import math.ControlDescent
import math.PhasePairs

/-!
# Extending controls without an orientation assumption

Any symmetry of the density matrices has a unitary square, even when
it reverses complex orientation. Extend a square root on the small
space and square its extension. This gives a unitary implementation
on the large space which agrees with the requested operation on the
whole image.
-/
namespace Theory.UnitaryLifts
noncomputable section
open Matrix QuantumOperations ModelOperations RegisterLocality RegisterExtension
open MatrixBasis KadisonWigner UnitaryActions MatrixInclusions PhasePairs

variable {k n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {R : Operations (Space n)}
  {j : Space k →ₗ[ℝ] Space n}

theorem square (states : R.states = (family n).states)
    {g : Module.End ℝ (Space n)} (hg : g ∈ R.changes) :
    g * g ∈ (family n).changes := by
  rcases MatrixSymmetries.forms (MatrixSymmetries.maximal states hg) with h|⟨U,hu,rfl⟩
  · exact (family n).changes.mul_mem h h
  obtain ⟨V,v,eq⟩ := reorient true U
  refine ⟨U * V,unitary_mul hu (v hu),LinearMap.ext fun x => Subtype.ext ?_⟩
  change conjN U (conjN U x.valᵀ)ᵀ = conjN (U * V) x.val
  have h := eq (orient true x.val)
  rw [undo_orient] at h
  rw [conjN_mul]
  exact congrArg (conjN U) h

/-- A single gate on the smaller space extends along the given chart. -/
def Lift (R : Operations (Space n)) (j : Space k →ₗ[ℝ] Space n)
    (g : Module.End ℝ (Space k)) : Prop :=
  ∃ f ∈ R.changes, ∀ x ∈ (family k).states, f (j x) = j (g x)

/-- To lift one unitary, request just one square root on the smaller
space. Choose it before seeing any of the larger control monoids. -/
theorem lift {g : Module.End ℝ (Space k)} (hg : g ∈ (family k).changes) :
    ∃ h ∈ (family k).changes, ∀ R : Operations (Space n), R.states = (family n).states →
      Lift R j h → ∃ U : M, Uᴴ * U = 1 ∧ turn U ∈ R.changes ∧
        ∀ x ∈ (family k).states, turn U (j x) = j (g x) := by
  obtain ⟨V,hv,rfl⟩ := hg
  obtain ⟨W,hw,rfl⟩ := root hv
  have gate : turn W ∈ (family k).changes := ⟨W,hw,rfl⟩
  refine ⟨_,gate,?_⟩
  rintro R large ⟨f,hf,h⟩
  obtain ⟨U,hu,e⟩ := square large hf
  refine ⟨U,hu,e ▸ R.changes.mul_mem hf hf,fun x hx => ?_⟩
  rw [← e,Module.End.mul_apply,h x hx,h _ (moves _ gate hx),turn_mul,Module.End.mul_apply]

/-- A target unitary preserving the image determines one gate to
request, without any restriction law on the actual devices. -/
theorem agree (inc : Inclusion j) {T : M} (ht : Tᴴ * T = 1)
    (onto : ⇑(turn T) '' (⇑j '' (family k).states) = ⇑j '' (family k).states) :
    ∃ h ∈ (family k).changes, ∀ R : Operations (Space n), R.states = (family n).states →
      Lift R j h → ∃ U : M, Uᴴ * U = 1 ∧ turn U ∈ R.changes ∧
        ∀ y ∈ ⇑j '' (family k).states, turn U y = turn T y := by
  obtain ⟨g,hg,eq⟩ := inc.restrict _ ⟨T,ht,rfl⟩ onto
  obtain ⟨h,hh,request⟩ := lift (j := j) hg
  refine ⟨_,hh,fun R large test => ?_⟩
  obtain ⟨U,hu,hU,act⟩ := request R large test
  refine ⟨U,hu,hU,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [act x hx,eq x hx]

end
end Theory.UnitaryLifts
