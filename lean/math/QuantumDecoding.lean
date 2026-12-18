import math.Holevo

/-!
# Entropy needed to read a noisy quantum memory

A finite alphabet can have any prior. The encoded states need not be
pure. The reader can apply a quantum channel, perform a measurement with
a different output alphabet, and then guess a label. The entropy of the
mean state must pay for both the information recovered and the entropy
inside the individual states.
-/
namespace Theory.QuantumDecoding
noncomputable section
open Real Matrix Shannon TraceDistance Holevo QuantumChannels
open scoped ComplexOrder MatrixOrder

variable {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]

structure Code (p : I → ℝ) (ρ : I → Matrix N N ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  positive : ∀ i, (ρ i).PosSemidef
  normalized : ∀ i, (ρ i).trace = 1

/-- An exact finite-dimensional channel followed by any finite POVM. -/
structure Reader (K : J → Matrix M N ℂ) (E : Y → Matrix M M ℂ) : Prop where
  trace : ∑ j, (K j)ᴴ * K j = 1
  positive : ∀ y, (E y).PosSemidef
  complete : ∑ y, E y = 1

variable {p : I → ℝ} {ρ : I → Matrix N N ℂ}
  {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ}

def law (ρ : I → Matrix N N ℂ) (K : J → Matrix M N ℂ) (E : Y → Matrix M M ℂ)
    (i : I) := readout E (evolve K (ρ i))

def withinCode (p : I → ℝ) (ρ : I → Matrix N N ℂ) :=
  ∑ i, p i * vonNeumann 1 (ρ i)

omit [DecidableEq I] in
theorem internal_nonneg (c : Code p ρ) : 0 ≤ withinCode p ρ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (c.nonneg i)
    (EntropyContinuity.entropy_range (c.positive i) (c.normalized i)).1

omit [DecidableEq I] [DecidableEq Y] in
theorem probabilities (c : Code p ρ) (r : Reader K E) (i : I) :
    (∀ y, 0 ≤ law ρ K E i y) ∧ ∑ y, law ρ K E i y = 1 := by
  have tr : (evolve K (ρ i)).trace = 1 := by
    rw [evolve,trace_sum,Locc.trace_kraus_rect K _ r.trace,c.normalized]
  exact measurement_odds _ (evolve_pos K (c.positive i)) tr E r.positive r.complete

omit [DecidableEq I] in
theorem information (c : Code p ρ) (r : Reader K E) :
    Fano.information p (law ρ K E) + withinCode p ρ ≤ vonNeumann 1 (average p ρ) := by
  have out := holevo c.nonneg (fun i => evolve_pos K (c.positive i)) r.positive r.complete
  exact le_sub_iff_add_le.mp (out.trans (chi_evolve_le r.trace c.nonneg c.positive))

/-- The decoder error is charged only on the wrong labels, keeping the
sharp alphabet factor in Fano's inequality. -/
def demand (p : I → ℝ) (ρ : I → Matrix N N ℂ) (ε : ℝ) :=
  shannon 1 p - qaryEntropy (Fintype.card I) ε + withinCode p ρ

theorem demand_le (c : Code p ρ) (r : Reader K E) (guess : Y → I) :
    demand p ρ (Fano.error p (law ρ K E) guess) ≤ vonNeumann 1 (average p ρ) := by
  have low := Fano.lower c.nonneg c.total (fun i => (probabilities c r i).1)
    (fun i => (probabilities c r i).2) guess
  exact (add_le_add_left low _).trans (information c r)

theorem basis_bound (c : Code p ρ) (r : Reader K E) (guess : Y → I)
    (U : Matrix.unitaryGroup N ℂ) :
    demand p ρ (Fano.error p (law ρ K E) guess) ≤ shannon 1 (readIn U (average p ρ)) :=
  (demand_le c r guess).trans (vonNeumann_le_diag_basis 1 zero_lt_one
    (average_pos c.nonneg c.positive) U)

theorem perfect (c : Code (Fano.uniform I) ρ) (r : Reader K E) (guess : Y → I)
    (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0) :
    log (Fintype.card I) + withinCode (Fano.uniform I) ρ ≤
      vonNeumann 1 (average (Fano.uniform I) ρ) := by
  have ne : 0 < Fintype.card I := by
    by_contra! h
    let := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa using c.total
  simpa only [demand,ok,qaryEntropy_zero,sub_zero,Fano.uniform_value ne] using demand_le c r guess

end
end Theory.QuantumDecoding
