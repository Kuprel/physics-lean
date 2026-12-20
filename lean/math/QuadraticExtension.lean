import math.QuadraticBlock

/-!
# Completing a level while preserving the ladder

All new basis vectors outside the image are killed by lowering.
This gives the diagonal formula at the next level and makes the
construction iterate without an assumption on multiplicities.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis Module
open scoped InnerProductSpace
variable {n p : ℕ} [NeZero n] {h : 2 ≤ n}
    (b : Block h p) (c : OrthonormalBasis (Shell n (p+2)) ℂ (Level n (p+2)))

def Extended : Prop := ∀ a, c (advance h a) = raised b a

theorem kernel (e : Extended b c) {a : Shell n (p+2)} (ha : a.val (pair h) = 0) :
    destroy h p (c a) = 0 := by
  rw [← b.basis.sum_repr' (destroy h p (c a))]
  apply Finset.sum_eq_zero
  intro i _
  have ne : advance h i ≠ a := by
    rintro rfl
    exact (has_parent h _).mp ⟨i,rfl⟩ ha
  rw [← paired,raise_identity b,← e i,inner_smul_left,c.orthonormal.2 ne,mul_zero,zero_smul]

theorem diagonal_next (e : Extended b c) (a : Shell n (p+2)) :
    destroy h (p+2) (create n (p+2) (c a)) = (rate h a.val : ℂ)^2 • c a := by
  rw [commutator,rate_sq]
  by_cases z : a.val (pair h) = 0
  · rw [kernel b c e z,map_zero,add_zero,z,step_base]
    push_cast
    rfl
  · obtain ⟨i,rfl⟩ := (has_parent h a).mpr z
    rw [e i,lower_identity,map_smul,raise_identity b,smul_smul,← sq,rate_sq,← add_smul]
    change _ = (step n (p+2) (next h i.val (pair h)) : ℂ) • raised b i
    rw [next_count,step_succ]
    push_cast
    rfl

theorem extension : ∃ d : Block h (p+2), Extended b d.basis := by
  have card : finrank ℂ (Level n (p+2)) = Fintype.card (Shell n (p+2)) := by
    rw [matrix_count,count,Nat.card_eq_fintype_card]
  obtain ⟨d,hd⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    card (prescribed_orthonormal b)
  have e : Extended b d := fun a =>
    (hd _ (Or.inl ⟨a,rfl⟩)).trans (prescribed_raised b a)
  exact ⟨⟨d,fun ne i hi => (hd _ (Or.inr ⟨hi,ne⟩)).trans (prescribed_special b i hi ne),
    diagonal_next b d e⟩,e⟩

def start (h : 2 ≤ n) : Block h 0 where
  basis := block n 0
  fixed _ := block_marked
  diagonal a := by
    have z := low_charge a (by decide)
    rw [block_marked a (Or.inl z),vacuum_special,vacuum_step,rate_sq,z,
      Finsupp.zero_apply,step_base]
    simp

def absent (h : 2 ≤ n) : Block h 1 where
  basis := block n 1
  fixed _ := block_marked
  diagonal a := (no_first a).elim

def blocks (h : 2 ≤ n) : (p : ℕ) → Block h p
  | 0 => start h
  | 1 => absent h
  | p+2 => (extension (blocks h p)).choose

theorem bridge (h : 2 ≤ n) (p : ℕ) :
    Extended (blocks h p) (blocks h (p+2)).basis := by
  rw [blocks]
  exact (extension (blocks h p)).choose_spec

end
end Theory.MatrixOscillator.PairMode
