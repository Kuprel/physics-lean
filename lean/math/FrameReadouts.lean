import math.FrameChannels
import math.Measurement

/-!
# Finite readouts on frame probabilities

A nonnegative normalized family of affine readings is exactly a POVM.
The canonical square-root instrument is a construction from the inferred
operators. Implementing it with a laboratory device is a separate question.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms Composite Measurement
open QuantumChannels QuantumCode
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "M" => Matrix ι ι ℂ

structure Readout (f : κ → ListSpace ι → ℝ) : Prop where
  question : ∀ j, Question (f j)
  total : ∀ p, Law p → ∑ j, f j p = 1

structure POVM (f : κ → ListSpace ι → ℝ) (E : κ → M) : Prop where
  pos : ∀ j, (E j).PosSemidef
  complete : ∑ j, E j = 1
  read : ∀ j p, Law p → f j p = odds (E j) (decode ι p)

variable {f : κ → ListSpace ι → ℝ} {E : κ → Matrix ι ι ℂ}

theorem POVM.effect (h : POVM f E) (i : κ) : Effect (E i) := by
  have le : E i ≤ (1 : M) :=
    (Finset.single_le_sum (fun j _ => (h.pos j).nonneg) (Finset.mem_univ i)).trans_eq h.complete
  exact ⟨h.pos i,(sub_nonneg.mpr le).posSemidef⟩

omit [DecidableEq ι] in
private theorem total_odds (F : κ → M) (X : M) :
    odds (∑ j, F j) X = ∑ j, odds (F j) X := by
  change ((∑ j, F j) * X).trace.re = ∑ j, (F j * X).trace.re
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum]

private theorem one_odds {X : M} (hx : X ∈ densities ι) : odds (1 : M) X = 1 := by
  change ((1 : M) * X).trace.re = 1
  rw [Matrix.one_mul,hx.2,Complex.one_re]

/-- Outcome probabilities determine every effect, including for
overcomplete outcomes and zero-probability labels. -/
theorem readout_iff (f : κ → ListSpace ι → ℝ) :
    Readout f ↔ ∃! E : κ → M, POVM f E := by
  constructor
  · intro h
    choose E data uniq using fun i => (question_iff _).mp (h.question i)
    have pos (j : κ) := (data j).1.1
    refine ⟨E,⟨pos,?_,fun j => (data j).2⟩,?_⟩
    · apply separate (posSemidef_sum _ (fun j _ => pos j)).isHermitian isHermitian_one
      intro X hx
      rw [total_odds,one_odds hx,← h.total _ (table_law hx)]
      apply Finset.sum_congr rfl
      intro j _
      rw [(data j).2 _ (table_law hx),decode_table hx.1.isHermitian]
    · intro F hf
      exact funext fun j => uniq j (F j) ⟨hf.effect j,hf.read j⟩
  · rintro ⟨E,h,_⟩
    constructor
    · intro j
      apply (question_iff _).mpr
      refine ⟨E j,⟨h.effect j,h.read j⟩,?_⟩
      rintro F ⟨hf,he⟩
      apply separate hf.1.isHermitian (h.pos j).isHermitian
      intro X hx
      have a := (he _ (table_law hx)).symm.trans (h.read j _ (table_law hx))
      rwa [decode_table hx.1.isHermitian] at a
    · intro p hp
      simp_rw [fun j => h.read j p hp]
      rw [← total_odds,h.complete,one_odds (law_coordinates hp).1]

/-- Unique nonnegative square roots provide one choice of instrument. -/
def roots (E : κ → M) (j : κ) : M := CFC.sqrt (E j)

omit [Fintype κ] in
theorem roots_self (E : κ → M) (j : κ) : (roots E j)ᴴ = roots E j :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian

theorem POVM.square (h : POVM f E) (j : κ) : roots E j * roots E j = E j :=
  CFC.sqrt_mul_sqrt_self _ (h.pos j).nonneg

theorem POVM.normalized (h : POVM f E) : ∑ j, (roots E j)ᴴ * roots E j = 1 := by
  simp only [roots_self,h.square,h.complete]

variable [DecidableEq κ]

/-- A coherent isometry into the original space times the label space. -/
def jointRecord (K : κ → M) (p : ListSpace ι) :=
  table (ι × κ) (Measurement.record K (decode ι p))

theorem record_process (K : κ → M) (hk : ∑ j, (K j)ᴴ * K j = 1) :
    Process (jointRecord K) := by
  let A (_ : Unit) := writer K
  have hn : ∑ j, (A j)ᴴ * A j = 1 := by simp [A,writer_isometry K hk]
  have he : jointRecord K = action (operation A) := by
    funext p
    change table _ (Measurement.record K _) = table _ (evolve A _)
    simp only [evolve,Fintype.sum_unique,A,Measurement.record]
  rw [he]
  exact channel_process (channel hn)

theorem POVM.record_probability (h : POVM f E) {p : ListSpace ι} (hp : Law p) (j : κ) :
    (ptraceA (decode _ (jointRecord (roots E) p)) j j).re = f j p := by
  have hx := (law_coordinates hp).1
  have hr := record_state _ h.normalized hx.1 hx.2
  rw [jointRecord,decode_table hr.1.isHermitian,Measurement.record_probability,
    roots_self,h.square,trace_mul_comm,h.read _ _ hp]
  rfl

/-- Starting with no matrices, a normalized family of affine
questions admits a single coherent process with the given readout. -/
theorem Readout.instrument (h : Readout f) :
    ∃ K : κ → M, (writer K)ᴴ * writer K = 1 ∧ Process (jointRecord K) ∧
      ∀ p, Law p → ∀ j, (ptraceA (decode _ (jointRecord K p)) j j).re = f j p := by
  obtain ⟨E,he,_⟩ := (readout_iff _).mp h
  exact ⟨roots E,writer_isometry _ he.normalized,record_process _ he.normalized,
    fun _ hp => he.record_probability hp⟩

end
end Theory.FrameTheory
