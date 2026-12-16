import FromAxioms.ClassicalContinuity

/-!
# Fano's inequality for a finite readout

The output alphabet may differ from the message alphabet. A decoder
assigns one guess to each output. At a fixed output, the wrong messages
therefore occupy at most W − 1 slots. Summing their entropy costs and
accounting for the error flag gives the bound at the actual error rate.
-/

namespace FromAxioms.Fano

open Finset Real Shannon EntropySplitting ClassicalContinuity
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {p : X → ℝ} {P : X → Y → ℝ}

/-- Output distribution for prior p and conditional probabilities P. -/
def output (p : X → ℝ) (P : X → Y → ℝ) (y : Y) := ∑ i, p i * P i y

/-- Classical mutual information in nats, as output entropy minus
the average of the conditional output entropies. -/
def information (p : X → ℝ) (P : X → Y → ℝ) :=
  shannon 1 (output p P) - ∑ i, p i * shannon 1 (P i)

def uniform (X : Type*) [Fintype X] (_ : X) := 1 / (Fintype.card X : ℝ)

theorem uniform_nonneg (i : X) : 0 ≤ uniform X i := by unfold uniform; positivity

theorem uniform_sum (h : 0 < Fintype.card X) : ∑ i, uniform X i = 1 := by
  simp [uniform, (Nat.cast_ne_zero (R := ℝ)).mpr h.ne']

theorem uniform_value (h : 0 < Fintype.card X) :
    shannon 1 (uniform X) = log (Fintype.card X) := by
  exact (uniform_entropy 1 h).trans (one_mul _)

omit [Fintype Y] in
theorem output_nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ i y, 0 ≤ P i y) (y : Y) :
    0 ≤ output p P y := sum_nonneg fun i _ => mul_nonneg (hp i) (hq i y)

theorem output_sum (ha : ∑ i, p i = 1) (hb : ∀ i, ∑ y, P i y = 1) :
    ∑ y, output p P y = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, hb, mul_one, ha]

/-- Sum the entropy contributions of the joint distribution by rows. -/
theorem chain_rule (p : X → ℝ) (hb : ∀ i, ∑ y, P i y = 1) :
    ∑ y, shannon 1 (fun i => p i * P i y) =
      shannon 1 p + ∑ i, p i * shannon 1 (P i) := by
  simp only [entropy_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [entropy_sum] using entropy_scale (p i) (hb i)

theorem information_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) : information p P ≤ shannon 1 p := by
  apply sub_le_iff_le_add.mpr
  rw [← chain_rule p hb, entropy_sum]
  exact sum_le_sum fun y _ => mass_le_entropy (fun i => mul_nonneg (hp i) (hq i y)) rfl

variable [DecidableEq X]

/-- Total joint probability of an incorrect guess. -/
def error (p : X → ℝ) (P : X → Y → ℝ) (guess : Y → X) :=
  ∑ y, ∑ i ∈ univ.erase (guess y), p i * P i y

/-- Fano's bound for an arbitrary prior and an arbitrary decoder. -/
theorem lower (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) :
    shannon 1 p - qaryEntropy (Fintype.card X) (error p P guess) ≤ information p P := by
  let s := fun y => p (guess y) * P (guess y) y
  let e := fun y => ∑ i ∈ univ.erase (guess y), p i * P i y
  have hs : ∀ y, 0 ≤ s y := fun y => mul_nonneg (hp _) (hq _ y)
  have he : ∀ y, 0 ≤ e y := fun y => sum_nonneg fun i _ => mul_nonneg (hp i) (hq i y)
  have ho : s + e = output p P := funext fun y =>
    add_sum_erase univ (fun i => p i * P i y) (mem_univ (guess y))
  have te : ∑ y, e y = error p P guess := rfl
  have ts : ∑ y, s y = 1 - error p P guess := by
    have h := output_sum ha hb
    rw [← ho] at h
    simp only [Pi.add_apply, sum_add_distrib, te] at h
    exact eq_sub_of_add_eq h
  have flag := le_entropy_add hs he ts te
  rw [ho, sub_add_cancel, negMulLog_one] at flag
  have bound := sum_le_sum (s := univ) fun y _ =>
    FromAxioms.ClassicalContinuity.entropy_erase (fun i => mul_nonneg (hp i) (hq i y))
      (guess y) (t := e y) rfl
  rw [chain_rule p hb, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul, te,
    ← entropy_sum s, ← entropy_sum e] at bound
  obtain ⟨i, _⟩ := missing_coordinate ha ha
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨i⟩), information]
  linarith

/-- W equiprobable inputs. The decoder can use a different finite
alphabet Y, for instance the full set of detector outcomes. -/
theorem fano (hw : 2 ≤ Fintype.card X) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ) - 1) ≤
      information (uniform X) P := by
  have hw' : 0 < Fintype.card X := by omega
  have h := lower uniform_nonneg (uniform_sum hw') hq hb guess
  rw [uniform_value hw', qaryEntropy] at h
  push_cast at h
  dsimp only
  linarith

theorem perfect_readout (hw : 0 < Fintype.card X) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) (hz : error (uniform X) P guess = 0) :
    information (uniform X) P = log (Fintype.card X) := by
  have h := lower uniform_nonneg (uniform_sum hw) hq hb guess
  rw [uniform_value hw, hz, qaryEntropy_zero, sub_zero] at h
  exact le_antisymm ((information_le uniform_nonneg hq hb).trans_eq (uniform_value hw)) h

end
end FromAxioms.Fano
