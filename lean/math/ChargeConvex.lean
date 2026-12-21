import math.MassPairDefect
import math.LaplaceClosure

/-!
# Passing a rate from a continuous mixture to each component

A nonnegative sequence with increasing increments must grow at least
linearly after any positive increment. If the sequence depends
continuously on a parameter with full support, the same obstruction
holds for the average.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem growth {u : ℕ → ℝ} (a : ∀ j, 0 ≤ u j)
    (c : Monotone fun j => u (j+1) - u j) (n k : ℕ) :
    k * max (u (n+1)-u n) 0 ≤ u (n+k) := by
  rcases le_total (u (n+1)-u n) 0 with e|e
  · rw [max_eq_right e,mul_zero]
    exact a _
  rw [max_eq_left e]
  induction k with
  | zero => simpa using a n
  | succ k ih =>
    have j : u (n+1)-u n ≤ u (n+k+1)-u (n+k) := c (Nat.le_add_right n k)
    rw [Nat.cast_succ]
    change ((k:ℝ)+1)*(u (n+1)-u n) ≤ u (n+k+1)
    linarith only [ih,j]

theorem component {f : X → ℕ → ℝ} {C : ℝ}
    (c : ∀ n, Continuous fun x => f x n) (a : ∀ x j, 0 ≤ f x j)
    (s : ∀ x, Monotone fun n => f x (n+1)-f x n)
    (u : ∀ᶠ n in atTop, (∫ x, f x n ∂μ) ≤ C) (x : X) : Antitone (f x) := by
  apply antitone_nat_of_succ_le
  intro n
  by_contra! e
  let b (y : X) := max (f y (n+1)-f y n) 0
  have h : Continuous b := ((c _).sub (c _)).max continuous_const
  have p : 0 < ∫ y, b y ∂μ :=
    h.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun _ => le_max_right _ _) (x:=x) ((sub_pos.mpr e).trans_le (le_max_left _ _)).ne'
  have l : Tendsto (fun k : ℕ => (k:ℝ) * ∫ y, b y ∂μ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const p
  obtain ⟨k,g,d⟩ := ((l.eventually (eventually_gt_atTop C)).and
    ((tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id).eventually u)).exists
  apply g.not_ge
  rw [← integral_const_mul]
  exact (integral_mono ((h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul (k:ℝ))
      ((c _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => growth (a y) (s y) n k)).trans d

open MassLaplace LaplaceTests
variable {F : ℝ → ℝ} {m : ℝ}

def scaledDrop (m : ℝ) (F : ℝ → ℝ) := defect m (observations F)

theorem scaled_nonneg (p : Positive F) (m : ℝ) (n : ℕ) : 0 ≤ scaledDrop m F n :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr (p.antitone
    (show 0 < (n+1:ℝ) by positivity) (show 0 < (↑(n+1:ℕ)+1:ℝ) by positivity)
    (by rw [Nat.cast_succ]; linarith)))

theorem scaled_convex (p : Positive F) (m : ℝ) :
    Monotone fun n => scaledDrop m F (n+1)-scaledDrop m F n := by
  obtain ⟨ν,r⟩ := represent p
  unfold scaledDrop
  rw [← plain r]
  exact convex_defect (regular_of_repr r) (supported.mpr r.support) m

theorem scaled_gap {ν : Measure ℝ} (r : Represents F ν)
    (a : Antitone (scaledDrop m F)) : ν (Ioo 0 m) = 0 := by
  exact cools_window r (Eventually.of_forall fun n => by
    have e := sub_nonpos.mpr (a (Nat.le_succ n))
    rw [scaledDrop,defect_step,neg_mul,neg_nonpos] at e
    exact (cools_iff _ _ _).mpr (nonneg_of_mul_nonneg_right e (exp_pos _))).frequently

end
end Theory.ChargeDecay
