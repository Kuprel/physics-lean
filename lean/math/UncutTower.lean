import math.TraceCounting
import math.BosonLevels

/-!
# The obstruction to an untruncated bosonic spectrum

Compare with one independent boson for each integer charge at least
two. Its fixed-energy sectors agree with those of the finite-rank
singlets through charge n. Already at n+1 the dimension is larger
by one. This rules out any dictionary matching time translations
with this free tower.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open DiagonalEnergy EnergyMultiplicities Module

abbrev Uncut := ℕ →₀ ℕ
def frequency (i : ℕ) := i+2
def energy (a : Uncut) := Finsupp.weight frequency a
def tower := BosonLevels.flow energy
abbrev AllShell (p : ℕ) := {a : Uncut // energy a = p}

variable {n p : ℕ}

theorem include_weight (a : Counts n) :
    energy (Finsupp.embDomain Fin.valEmbedding a) = charge a := by
  rw [energy,Finsupp.weight_apply,Finsupp.sum_embDomain]
  rfl

def includeShell (a : Shell n p) : AllShell p :=
  ⟨Finsupp.embDomain Fin.valEmbedding a.val, (include_weight a.val).trans a.property⟩

theorem all_modes (h : p ≤ n) : Function.Bijective (includeShell (p := p) (n := n)) := by
  refine ⟨fun _ _ e => Subtype.ext (Finsupp.embDomain_injective Fin.valEmbedding
    (congrArg Subtype.val e)), ?_⟩
  intro a
  have r : a.val ∈ Set.range (Finsupp.embDomain (Fin.valEmbedding (n := n-1))) := by
    apply (Finsupp.mem_range_embDomain_iff _ _).mpr
    intro i hi
    have e : i+2 ≤ p :=
      (Finsupp.le_weight_of_ne_zero' frequency (Finsupp.mem_support_iff.mp hi)).trans_eq a.property
    exact ⟨⟨i,by omega⟩,rfl⟩
  obtain ⟨b,hb⟩ := r
  have e : charge b = p := by rw [← include_weight,hb]; exact a.property
  exact ⟨⟨b,e⟩,Subtype.ext hb⟩

instance finite_all_shell (p : ℕ) : Finite (AllShell p) :=
  Finite.of_surjective _ (all_modes (n := p) le_rfl).2

theorem uncut_dimension (p : ℕ) : finrank ℂ (level tower p) = Nat.card (AllShell p) :=
  BosonLevels.dimension energy p

theorem below (h : p ≤ n) : finrank ℂ (level tower p) = count n p := by
  rw [uncut_dimension]
  exact Nat.card_congr (Equiv.ofBijective _ (all_modes h)).symm

theorem mismatch (n : ℕ) [NeZero n] :
    finrank ℂ (level tower (↑(n+1 : ℕ) : ℝ)) = finrank ℂ (level (matrixFlow n) (↑(n+1 : ℕ) : ℝ)) + 1 := by
  rw [below le_rfl,matrix_count]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact first_difference n

theorem time_obstruction (n : ℕ) [NeZero n] :
    ¬ ∃ U : Space Uncut ≃ₗᵢ[ℂ] MatrixSpace n,
       ∀ t x, U (tower.U t x) = (matrixFlow n).U t (U x) := by
  rintro ⟨U,h⟩
  have d := mismatch n
  rw [same_dimension U h] at d
  omega

end
end Theory.MatrixOscillator.TraceBasis
