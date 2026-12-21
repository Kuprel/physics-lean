import math.HaarGrid

/-!
# A rational estimate with error at most four times the mesh tolerance

Use the same finite grid at every step. Compare the average with the
current center minus three error units. Whichever answer the bounded
search gives, moving the center by half the remaining search radius
in that direction preserves the three-unit allowance.
-/
namespace Theory.HaarEstimate
set_option autoImplicit false
open MeasureTheory HaarGrid

variable {n : ℕ} (δ : ℚ) (A : Fin n → Fin n → ℚ)

def shift (y : ℚ) (i j : Fin n) := A i j - y + 3*δ

def center : ℕ → ℚ
  | 0 => 0
  | k+1 =>
    let y := center k
    let r := FiniteGame.bound A / 2^(k+1)
    if test δ (shift δ A y) then y + r else y - r

def steps := (Nat.log 2 ⌈FiniteGame.bound A / δ⌉₊).succ

def estimate := center δ A (steps δ A)

theorem radius (d : 0 < δ) : (FiniteGame.bound A:ℝ) / 2^(steps δ A) ≤ δ := by
  have h : FiniteGame.bound A / δ ≤ (2:ℚ) ^ steps δ A := by
    apply le_trans (Nat.le_ceil _)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈FiniteGame.bound A/δ⌉₊).le
  rw [div_le_iff₀ d,mul_comm] at h
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h

noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  {δ : ℚ} {A : Fin n → Fin n → ℚ} {f : C(G,ℝ)} {u : Fin n → G}
  (c : Covers f u δ) (t : Table f u δ A)

include c t in
omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem initial : |∫ x, f x ∂μ| ≤ (FiniteGame.bound A:ℝ) + 3*δ := by
  have h (x : G) : ‖f x‖ ≤ (FiniteGame.bound A:ℝ) + 3*δ := by
    obtain ⟨i,b,_⟩ := c x
    obtain ⟨j,_,a⟩ := c 1
    have l := abs_le.mp (b 1)
    have m := abs_le.mp (a (u i))
    simp only [mul_one] at l m
    rw [Real.norm_eq_abs,abs_le]
    have r := abs_le.mp (FiniteGame.covers A i j)
    have e := abs_le.mp (t i j)
    constructor <;> linarith
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Filter.Eventually.of_forall h)

variable [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] [SecondCountableTopology G]
  (d : 0 < δ)
include c t d

theorem compare (y : ℚ) :
    let w := ∫ x, f x ∂μ
    let b := test δ (shift δ A y)
    (b = true → (y:ℝ) - 3*δ < w) ∧ (b = false → w ≤ (y:ℝ) + 2*δ) := by
  let F := f - ContinuousMap.const G ((y:ℝ) - 3*δ)
  have g : Covers F u δ := by
    intro x
    obtain ⟨i,l,r⟩ := c x
    exact ⟨i,fun z => by simpa [F] using l z,fun z => by simpa [F] using r z⟩
  have a : Table F u δ (shift δ A y) := by
    intro i j
    simp only [F,ContinuousMap.sub_apply,ContinuousMap.const_apply,shift]
    push_cast
    rw [show (A i j:ℝ) - y + 3*δ - (f (u i*u j) - (y - 3*δ)) =
      A i j - f (u i*u j) by ring]
    exact t i j
  have e : (∫ x, F x ∂μ) = (∫ x, f x ∂μ) - ((y:ℝ) - 3*δ) := by
    have l : Integrable f μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [F,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    rw [integral_sub l (integrable_const _),integral_const,probReal_univ,one_smul]
  constructor
  · intro yes
    have h := sound μ g a yes
    rw [e] at h
    exact sub_pos.mp h
  intro no
  by_contra! h
  obtain ⟨v,m⟩ := TopologicalSpace.exists_dense_seq G
  have j := complete μ m d g a (by rw [e]; linarith)
  exact Bool.false_ne_true (no.symm.trans j)

theorem error (k : ℕ) :
    |(center δ A k:ℝ) - ∫ x, f x ∂μ| ≤ (FiniteGame.bound A:ℝ) / 2^k + 3*δ := by
  induction k with
  | zero =>
    simpa only [center,Rat.cast_zero,zero_sub,abs_neg,pow_zero,div_one] using initial μ c t
  | succ k ih =>
    have h := compare μ c t d (center δ A k)
    have p : 0 < (δ:ℝ) := by exact_mod_cast d
    rw [abs_le] at ih ⊢
    rw [center]
    rw [pow_succ,← div_div]
    split
    next a =>
      push_cast
      rw [pow_succ,← div_div]
      constructor <;> linarith [h.1 a]
    next a =>
      push_cast
      rw [pow_succ,← div_div]
      constructor <;> linarith [h.2 (Bool.eq_false_iff.mpr a)]

theorem accurate : |(estimate δ A:ℝ) - ∫ x, f x ∂μ| ≤ 4*δ := by
  exact (error μ c t d _).trans (by linarith only [radius δ A d])

end
end Theory.HaarEstimate
