import math.QuadraticExtension

/-!
# A choice of energy bases respecting the quadratic mode

Charge two is already fixed by raising the vacuum. Its normalization
agrees with the independently defined projection of the matrix trace.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis
variable {n p : ℕ} [NeZero n]

def noModes (n : ℕ) : Shell n 0 := ⟨0,map_zero _⟩

theorem start_empty (h : 2 ≤ n) : (blocks h 0).basis (noModes n) = vacuum n := by
  rw [(blocks h 0).fixed (by decide) _ (Or.inl rfl),vacuum_special]

theorem advanced (h : 2 ≤ n) (a : Shell n p) :
    create n p ((blocks h p).basis a) =
      (rate h a.val : ℂ) • (blocks h (p+2)).basis (advance h a) := by
  rw [raise_identity (blocks h p),bridge h p a]

theorem pair_normalization (h : 2 ≤ n) :
    (blocks h 2).basis (advance h (noModes n)) = special n 2 := by
  let a := noModes n
  let b := (blocks h 2).basis (advance h a)
  have e : Slater.single n 2 = (rate h a.val : ℂ) • b.val := by
    rw [raw_pair,← start_empty h,advanced h]
    rfl
  have ne := rate_ne h a.val
  have w : ‖b.val‖ = 1 := (blocks h 2).basis.orthonormal.1 _
  apply Subtype.ext
  rw [special_positive (by decide),e,norm_smul,w,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (rate_pos h a.val),inv_smul_smul₀ ne]

theorem all_marked (h : 2 ≤ n) (a : Shell n p) (ha : a ∈ marked n p) :
    (blocks h p).basis a = special n p := by
  by_cases z : p = 2
  · subst p
    have w : advance h (noModes n) ∈ marked n 2 := by
      right
      exact ⟨pair h,show (0 : Counts n) + oneMode (pair h) = _ from zero_add _⟩
    have eq : a = advance h (noModes n) :=
      congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : marked n 2) ⟨_,w⟩)
    rw [eq,pair_normalization]
  exact (blocks h p).fixed z a ha

def aligned (n p : ℕ) [NeZero n] : OrthonormalBasis (Shell n p) ℂ (Level n p) :=
  if h : 2 ≤ n then (blocks h p).basis else block n p

theorem aligned_marked (a : Shell n p) (ha : a ∈ marked n p) :
    aligned n p a = special n p := by
  unfold aligned
  split
  next h => exact all_marked h a ha
  next => exact block_marked a ha

end
end Theory.MatrixOscillator.PairMode
