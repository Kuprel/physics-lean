import math.EnergyMultiplicities
import math.TraceOccupation

/-!
# Exact multiplicities of both Hamiltonians

A shell is the set of counts of modes 2 through n with prescribed
total weight. Each count contributes one vector to a basis, with no
assumption of orthogonality among different trace products.
-/
noncomputable section
set_option autoImplicit false
open Submodule Module
namespace Theory.EnergyMultiplicities

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Stone.Flow E} {G : Stone.Flow H} {ι : Type*} {v : ι → E} {q : ι → ℕ}

theorem natural_level (total : CyclicIsometry.Total v) (eigen : ∀ i, v i ∈ level F (q i))
    (p : ℕ) [h : Finite {i // q i = p}] :
    level F p = span ℂ (Set.range fun i : {i // q i = p} => v i.val) := by
  let : Finite {i // (q i : ℝ) = p} := by simp only [Nat.cast_inj]; exact h
  rw [full_level total eigen p]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨⟨i,Nat.cast_inj.mp hi⟩,rfl⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨⟨i,congrArg Nat.cast hi⟩,rfl⟩

theorem multiplicity (total : CyclicIsometry.Total v) (eigen : ∀ i, v i ∈ level F (q i))
    (indep : LinearIndependent ℂ v) (p : ℕ) [Finite {i // q i = p}] :
    finrank ℂ (level F p) = Nat.card {i // q i = p} := by
  let := Fintype.ofFinite {i // q i = p}
  rw [natural_level total eigen p,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (indep.comp Subtype.val Subtype.val_injective)

theorem same_level (U : E ≃ₗᵢ[ℂ] H) (time : ∀ t x, U (F.U t x) = G.U t (U x)) (a : ℝ) :
    (level F a).map U.toLinearEquiv.toLinearMap = level G a := by
  ext y
  obtain ⟨x,rfl⟩ := U.surjective y
  constructor
  · rintro ⟨v,hv,e⟩
    obtain rfl := U.injective (show U v = U x from e)
    intro t
    rw [← time,hv,map_smul]
  · intro hx
    refine ⟨x,fun t => U.injective ?_,rfl⟩
    rw [time,hx,map_smul]

theorem same_dimension (U : E ≃ₗᵢ[ℂ] H) (time : ∀ t x, U (F.U t x) = G.U t (U x)) (a : ℝ) :
    finrank ℂ (level F a) = finrank ℂ (level G a) := by
  rw [← same_level U time a,LinearEquiv.finrank_map_eq]

end Theory.EnergyMultiplicities
namespace Theory.MatrixOscillator.TraceBasis
open EnergyMultiplicities

def count (n p : ℕ) := Nat.card (Shell n p)

local instance shell_finite (n p : ℕ) : Finite {i : Counts n // charge i = p} := finite_shell n p

variable {n : ℕ} [NeZero n]

theorem state_level (a : Counts n) : state a ∈ level (matrixFlow n) (charge a) := state_time a

theorem shell_span (p : ℕ) :
    level (matrixFlow n) p = span ℂ (Set.range (fun a : Shell n p => state a.val)) :=
  natural_level total_states state_level p

instance finite_level (n p : ℕ) [NeZero n] : FiniteDimensional ℂ (level (matrixFlow n) p) := by
  rw [shell_span]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem matrix_count (n p : ℕ) [NeZero n] : finrank ℂ (level (matrixFlow n) p) = count n p :=
  EnergyMultiplicities.multiplicity total_states state_level independent_states p

theorem particle_count (n p : ℕ) [NeZero n] : finrank ℂ (level (particleFlow n) p) = count n p := by
  rw [← same_dimension (unitary n) time,matrix_count]

theorem no_other_energy {x : MatrixSpace n} {a : ℝ} (e : x ∈ level (matrixFlow n) a)
    (ne : x ≠ 0) : ∃ u : Counts n, (charge u : ℝ) = a := by
  by_contra! h
  exact ne (total_states x fun u => different (state_level u) e (h u))

end Theory.MatrixOscillator.TraceBasis
end
