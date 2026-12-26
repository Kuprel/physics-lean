import math.Holevo
import math.StorageReadings

/-!
# A quantum realization of a tagged register

Condition the recorded distribution on its tag. The resulting diagonal
density matrices have disjoint support. Their uniform mixture recovers
the recorded probabilities, even when the tags have different numbers
of microscopic outcomes. The coordinate measurement attains the Holevo
quantity and the remaining entropy is identified exactly.
-/
namespace Theory.StorageReadings.Register
noncomputable section
open Real Matrix Shannon TraceDistance Holevo
open scoped ComplexOrder

variable {W : ℕ} (R : Register W)

def conditional (i : Fin W) (x : Fin R.size) : ℝ :=
  if R.tag x = i then W * R.p x else 0

theorem conditional_nonneg (i : Fin W) (x : Fin R.size) : 0 ≤ R.conditional i x := by
  unfold conditional
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (R.possible x).1.le
  · exact le_rfl

theorem conditional_total (i : Fin W) : ∑ x, R.conditional i x = 1 := by
  have hw : (W:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.messages.ne'
  rw [show (∑ x, R.conditional i x) =
      ∑ x ∈ Finset.univ.filter (fun x => R.tag x = i), (W:ℝ) * R.p x from
      (Finset.sum_filter (fun x => R.tag x = i) (fun x => (W:ℝ) * R.p x)).symm,← Finset.mul_sum,R.uniform]
  field_simp

theorem recover : Fano.output (Fano.uniform (Fin W)) R.conditional = R.p := by
  funext x
  have hw : (W:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.messages.ne'
  rw [Fano.output,Finset.sum_eq_single (R.tag x)]
  · rw [Fano.uniform,Fintype.card_fin,conditional,ite_eq_left rfl]
    field_simp
  · intro i _ ne
    rw [conditional,ite_eq_right (Ne.symm ne),mul_zero]
  · simp

def state (i : Fin W) := diagonal fun x => (R.conditional i x : ℂ)
def project (x : Fin R.size) : Matrix (Fin R.size) (Fin R.size) ℂ :=
  diagonal fun y => if y = x then 1 else 0

theorem density (i : Fin W) : (R.state i).PosSemidef ∧ (R.state i).trace = 1 := by
  refine ⟨real_diagonal_pos (R.conditional_nonneg i),?_⟩
  simp [state,trace,← Complex.ofReal_sum,conditional_total]

theorem measurement : (∀ x, (R.project x).PosSemidef) ∧ ∑ x, R.project x = 1 := by
  constructor
  · intro x
    exact PosSemidef.diagonal fun y => by split <;> simp
  · ext i j
    simp [project,Matrix.sum_apply,diagonal_apply,Matrix.one_apply]

theorem read (i : Fin W) : readout R.project (R.state i) = R.conditional i := by
  funext x
  simp [readout,project,state,diagonal_mul_diagonal,trace]

theorem exact_decode :
    Fano.error (Fano.uniform (Fin W)) (fun i => readout R.project (R.state i)) R.tag = 0 := by
  simp only [read,Fano.error]
  apply Finset.sum_eq_zero
  intro x _
  exact Finset.sum_eq_zero fun i hi => by
    rw [conditional,ite_eq_right (Ne.symm (Finset.mem_erase.mp hi).1),mul_zero]

theorem mixture : average (Fano.uniform (Fin W)) R.state = diagonal (fun i => (R.p i : ℂ)) := by
  ext i j
  simp only [average,state,Matrix.sum_apply,Matrix.smul_apply,diagonal_apply]
  by_cases h : i = j
  · subst j
    have eq := congrFun R.recover i
    simp only [ite_true,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sum]
    exact congrArg Complex.ofReal eq
  · simp [h]

private theorem diagonal_entropy {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) :
    vonNeumann 1 (diagonal fun i => (p i : ℂ)) = shannon 1 p := by
  simpa only [diagonal_apply_eq,Complex.ofReal_re] using
    (vonNeumann_eq_diag_iff 1 zero_lt_one (real_diagonal_pos hp)).mpr (by simp)

theorem entropy_state : vonNeumann 1 (average (Fano.uniform (Fin W)) R.state) = entropy R := by
  rw [mixture,diagonal_entropy (fun i => (R.possible i).1.le)]
  simp [entropy,shannon,Finset.sum_neg_distrib]

/-- The coordinate measurement attains the information bound exactly. -/
theorem saturates :
    Fano.information (Fano.uniform (Fin W)) (fun i => readout R.project (R.state i)) =
      chi (Fano.uniform (Fin W)) R.state ∧
    chi (Fano.uniform (Fin W)) R.state = log W := by
  have exact_read : Fano.information (Fano.uniform (Fin W)) R.conditional = log W := by
    have h := Fano.perfect_readout (X := Fin W) (by simpa using R.messages)
      R.conditional_nonneg R.conditional_total R.tag (by simpa only [read] using R.exact_decode)
    rwa [Fintype.card_fin] at h
  have equal : chi (Fano.uniform (Fin W)) R.state =
      Fano.information (Fano.uniform (Fin W)) R.conditional := by
    rw [chi,mixture,diagonal_entropy (fun i => (R.possible i).1.le),Fano.information,R.recover]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (_ * ·) (diagonal_entropy (R.conditional_nonneg i)))
  simp only [read]
  exact ⟨equal.symm,equal.trans exact_read⟩

/-- Entropy in excess of the recoverable message is precisely the mean
entropy within a tag. -/
theorem entropy_split : entropy R = log W +
    ∑ i, Fano.uniform (Fin W) i * vonNeumann 1 (R.state i) := by
  rw [← R.saturates.2,chi,R.entropy_state,sub_add_cancel]

end
end Theory.StorageReadings.Register
