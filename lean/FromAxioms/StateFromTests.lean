import Mathlib

/-!
# State representation from a reference bit

The tested system S, reference bit B and composite J start as abstract types.
Only the bit has a finite determining list of tests. In particular S has no
separation axiom and J has no assumed product preparations.

We use a bit that can actually be prepared alongside the system. Marginals
are maps to the local state types. Each test names a binary event, including
events grouped from local readouts. For events e,f write p, b for the two
marginal probabilities and q for the joint probability. The four entries
are q, p-q, b-q and (1-p)-(b-q). The last two bounds in Experiment express
exactly their nonnegativity.
-/

namespace FromAxioms.StateFromTests
open Set
noncomputable section

structure Experiment (S B J T U : Type*) where
  left : J → S
  right : J → B
  read : S → T → ℝ
  bit : B → U → ℝ
  both : J → T → U → ℝ
  probLeft : ∀ s e, read s e ∈ Icc (0:ℝ) 1
  probBit : ∀ b f, bit b f ∈ Icc (0:ℝ) 1
  yes : ∀ z e f, both z e f ∈ Icc 0 (read (left z) e)
  no : ∀ z e f, bit (right z) f - both z e f ∈ Icc 0 (1 - read (left z) e)

variable {S B J T U : Type*} (E : Experiment S B J T U)

/-- Any specified local states occur together as marginals. -/
def A4 : Prop := ∀ s b, ∃ z, E.left z = s ∧ E.right z = b

/-- Only conditioning the reference bit is needed. The same conditional
state must reproduce all of its tests. No conditioning on null events. -/
def A5 : Prop := ∀ z e, let p := E.read (E.left z) e
  (0 < p → ∃ u, ∀ f, E.both z e f = p * E.bit u f) ∧
  (p < 1 → ∃ v, ∀ f, E.bit (E.right z) f - E.both z e f = (1-p) * E.bit v f)

/-- Equality of all local joint probabilities identifies the composite.
Including the two single-party marginals gives the full binary tables. -/
def A9 : Prop := ∀ z w, E.read (E.left z) = E.read (E.left w) →
  E.bit (E.right z) = E.bit (E.right w) → E.both z = E.both w → z = w

variable {n : ℕ} (tests : Fin n → U)

def coords (b : B) : Fin n → ℝ := fun i => E.bit b (tests i)

/-- Only the reference bit needs to be determined by a finite list. -/
def A7 : Prop := Function.Injective (coords E tests)

/-- Sequential closure in those probability coordinates. -/
def A8 : Prop := IsSeqClosed (range (coords E tests))

theorem pure_reference [Nonempty B] (h8 : A8 E tests) :
    ∃ b, coords E tests b ∈ (range (coords E tests)).extremePoints ℝ := by
  have sub : range (coords E tests) ⊆ Icc (0 : Fin n → ℝ) 1 := by
    rintro _ ⟨b,rfl⟩
    exact ⟨fun i => (E.probBit b (tests i)).1, fun i => (E.probBit b (tests i)).2⟩
  have compact := isCompact_Icc.of_isClosed_subset (isSeqClosed_iff_isClosed.mp h8) sub
  obtain ⟨x,hx⟩ := compact.extremePoints_nonempty (range_nonempty _)
  obtain ⟨b,rfl⟩ := hx.1
  exact ⟨b,hx⟩

/-- Purity precludes correlations with the tested system. -/
theorem factor (h5 : A5 E) (h7 : A7 E tests) (z : J)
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
  have same : u = E.right z := h7 (pureBit.2 (mem_range_self u) (mem_range_self v) split)
  rw [← same]
  exact hu f

/-- No injectivity of E.read is assumed. -/
theorem separation [Nonempty B] (h4 : A4 E) (h5 : A5 E) (h7 : A7 E tests)
    (h8 : A8 E tests) (h9 : A9 E) : Function.Injective E.read := by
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
def representation [Nonempty B] (h4 : A4 E) (h5 : A5 E) (h7 : A7 E tests)
    (h8 : A8 E tests) (h9 : A9 E) : S ≃ range E.read :=
  Equiv.ofInjective E.read (separation E tests h4 h5 h7 h8 h9)

/-- The equivalence preserves the original success probability of every test. -/
theorem representation_apply [Nonempty B] (h4 : A4 E) (h5 : A5 E) (h7 : A7 E tests)
    (h8 : A8 E tests) (h9 : A9 E) (x : S) (e : T) :
    (representation E tests h4 h5 h7 h8 h9 x).val e = E.read x e := rfl

end
end FromAxioms.StateFromTests
