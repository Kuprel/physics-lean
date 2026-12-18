import physics.Axioms

namespace Theory.StateFromTests
open Set Theory.Axioms
noncomputable section

variable {S B J T U : Type*} (E : Experiment S B J T U)

variable {n : ℕ} (tests : Fin n → U)

theorem pure_reference [Nonempty B] (h8 : A6 E tests) :
    ∃ b, coords E tests b ∈ (range (coords E tests)).extremePoints ℝ := by
  have sub : range (coords E tests) ⊆ Icc (0 : Fin n → ℝ) 1 := by
    rintro _ ⟨b,rfl⟩
    exact ⟨fun i => (E.probBit b (tests i)).1, fun i => (E.probBit b (tests i)).2⟩
  have compact := isCompact_Icc.of_isClosed_subset (isSeqClosed_iff_isClosed.mp h8) sub
  obtain ⟨x,hx⟩ := compact.extremePoints_nonempty (range_nonempty _)
  obtain ⟨b,rfl⟩ := hx.1
  exact ⟨b,hx⟩

/-- Purity precludes correlations with the tested system. -/
theorem factor (h5 : ConditionalStates E) (h7 : BitCoordinates E tests) (z : J)
    (pureBit : coords E tests (E.right z) ∈ (range (coords E tests)).extremePoints ℝ)
    (e : T) (f : U) :
    E.both z e f = E.read (E.left z) e * E.bit (E.right z) f := by
  let p := E.read (E.left z) e
  have hp : p ∈ Icc (0:ℝ) 1 := E.probLeft _ _
  change E.both z e f = p * _
  rcases hp.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact le_antisymm ((E.yes z e f).2.trans_eq h0.symm) (E.yes z e f).1
  rcases hp.2.eq_or_lt with h1 | h1
  · obtain ⟨lo,hi⟩ := E.no z e f
    change _ ≤ 1 - p at hi
    rw [h1, one_mul]
    linarith
  obtain ⟨u,hu⟩ := (h5 z e).1 h0
  obtain ⟨v,hv⟩ := (h5 z e).2 h1
  have split : coords E tests (E.right z) ∈
      openSegment ℝ (coords E tests u) (coords E tests v) := by
    refine ⟨p, 1-p, h0, sub_pos.mpr h1, by ring, ?_⟩
    funext i
    change p * E.bit u (tests i) + (1-p) * E.bit v (tests i) = E.bit (E.right z) (tests i)
    dsimp only [p]
    rw [← hu, ← hv]
    ring
  have same : u = E.right z := h7.1 (pureBit.2 (mem_range_self u) (mem_range_self v) split)
  rw [← same]
  exact hu f

/-- No injectivity of E.read is assumed. -/
theorem separation (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) : Function.Injective E.read := by
  letI := h7.2
  intro x y h
  obtain ⟨b,hb⟩ := pure_reference E tests h8
  obtain ⟨z,hx,hz⟩ := h4 x b
  obtain ⟨w,hy,hw⟩ := h4 y b
  have left : E.read (E.left z) = E.read (E.left w) := by rw [hx,hy,h]
  have right : E.bit (E.right z) = E.bit (E.right w) := by rw [hz,hw]
  have joint : E.both z = E.both w := by
    funext e f
    rw [factor E tests h5 h7 z (by rwa [hz]), factor E tests h5 h7 w (by rwa [hw]), left, right]
  exact hx.symm.trans ((congrArg E.left (h9 z w left right joint)).trans hy)

/-- State representation as a canonical equivalence with the attainable probability assignments. -/
def representation (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) : S ≃ range E.read :=
  Equiv.ofInjective E.read (separation E tests h4 h5 h7 h8 h9)

/-- The equivalence preserves the original success probability of every test. -/
theorem representation_apply (h4 : A9 E) (h5 : ConditionalStates E) (h7 : BitCoordinates E tests)
    (h8 : A6 E tests) (h9 : A11 E) (x : S) (e : T) :
    (representation E tests h4 h5 h7 h8 h9 x).val e = E.read x e := rfl
end
end Theory.StateFromTests
