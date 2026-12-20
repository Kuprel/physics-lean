import math.BMNUnitaryChain

/-!
# The unique real skew generator in a fixed finite band
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Modes
variable {M : ℕ} {g : ℝ}

/-- The quotient is zero on the diagonal by Lean's total division.
The diagonal energy comparison is proved separately. -/
def turn (g : ℝ) (m n : ℕ) :=
  (traceRate g m n - transition g m n)/(bulkEnergy g m - bulkEnergy g n)

def generator (M : ℕ) (g : ℝ) : Operator M :=
  of fun i j => turn g i.val j.val

theorem turn_skew (hg : 0 ≤ g) (m n : ℕ) :
    turn g n m = -turn g m n := by
  rw [turn,turn,rate_symmetric g n m,transition_symm hg n m,← neg_sub (bulkEnergy g m),
    div_neg_eq_neg_div]

theorem generator_skew (M : ℕ) (hg : 0 ≤ g) :
    generator M g ∈ skewAdjoint (Operator M) := by
  rw [skewAdjoint.mem_iff,star_eq_conjTranspose]
  ext i j
  simpa only [conjTranspose_apply,star_trivial,generator,of_apply,Matrix.neg_apply] using
    turn_skew hg i.val j.val

def Matches (g : ℝ) (X : Operator M) :=
  scattering M g + (free M g * X - X * free M g) = interaction M g

theorem match_entry (X : Operator M) (g : ℝ) : Matches g X ↔
    ∀ i j, transition g i.val j.val +
      (bulkEnergy g i.val - bulkEnergy g j.val) * X i j = traceRate g i.val j.val := by
  rw [Matches,← Matrix.ext_iff]
  simp only [Matrix.add_apply,entry_eq,Matrix.sub_apply,free,diagonal_mul,mul_diagonal,
    interaction,of_apply,sub_mul,mul_comm (X _ _)]

theorem commuting (M : ℕ) (hg : 0 < g) :
    Matches g (generator M g) := by
  rw [match_entry]
  intro i j
  by_cases e : i = j
  · subst i
    simp [traceRate,transition_diag hg.le,Modes.shift]
  have d : bulkEnergy g i.val - bulkEnergy g j.val ≠ 0 :=
    sub_ne_zero.mpr fun h => e (Fin.ext ((energy_strict hg).injective h))
  rw [generator,of_apply,turn,mul_div_cancel₀ _ d,add_sub_cancel]

theorem forced_generator (hg : 0 < g) {X : Operator M}
    (s : X ∈ skewAdjoint (Operator M)) (d : Matches g X) :
    X = generator M g := by
  rw [skewAdjoint.mem_iff,star_eq_conjTranspose] at s
  rw [match_entry] at d
  ext i j
  rw [generator,of_apply,turn]
  by_cases e : i = j
  · subst i
    have a := congrArg (fun A : Operator M => A j j) s
    simp only [conjTranspose_apply,star_trivial,Matrix.neg_apply] at a
    rw [sub_self,div_zero]
    linarith
  have k : bulkEnergy g i.val - bulkEnergy g j.val ≠ 0 :=
    sub_ne_zero.mpr fun h => e (Fin.ext ((energy_strict hg).injective h))
  rw [eq_div_iff k,mul_comm]
  linear_combination d i j

end
end Theory.PlaneWave.Comparison
