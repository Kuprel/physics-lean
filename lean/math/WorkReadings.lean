import math.TrialBounds
import math.EnergyTests
import math.GapResponse

/-!
# Work, inertia and a closed trial spectrum

The zero-frequency restoring force is linear. Compare the work along
the two sides of a rectangle in opposite orders. This tests even the
skew part, which is invisible to a diagonal energy measurement.
-/
namespace Theory
noncomputable section
open Set FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
  {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}

namespace WorkReadings

/-- Work on the segment from x to x+y is the displacement tested
against the sum of the endpoint forces in these energy units. -/
def conservative (B : E →ₗ[ℝ] E) (W : E → ℝ) : Prop :=
  ∀ x y, W (x+y) - W x = inner ℝ (B x + B (x+y)) y

theorem diagonal (work : conservative B W) (x : E) :
    W x - W 0 = inner ℝ (B x) x := by
  simpa only [zero_add,map_zero] using work 0 x

theorem symmetric (work : conservative B W) : B.IsSymmetric := by
  intro x y
  have a := work x y
  have b := work y x
  rw [add_comm y x] at b
  rw [map_add,inner_add_left,inner_add_left] at a
  rw [map_add,inner_add_left,inner_add_left] at b
  rw [real_inner_comm (B y) x]
  linarith [diagonal work x,diagonal work y]

/-- Test the change of force in every direction at squared frequency u. -/
def calibrated (B : E →ₗ[ℝ] E) (F : ℝ → E → E) : Prop :=
  (∀ x v, inner ℝ (F 0 x) v = inner ℝ (B x) v) ∧
    ∀ u, 0 ≤ u → ∀ x v,
      inner ℝ (F 0 x - F u x) v = u * inner ℝ x v

theorem kinetic (test : calibrated B F) {u : ℝ} (hu : 0 ≤ u) (x : E) :
    F u x = B x - u • x := by
  have e (v : E) : inner ℝ (F u x - (B x - u • x)) v = 0 := by
    have h := test.2 u hu x v
    rw [inner_sub_left,test.1] at h
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (e _))

theorem trial (work : conservative B W) (closed : IsClosed (s g))
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + (W x - W 0) + ε)
    (x : E) : ∃ e ∈ s g, e ≤ vac + inner ℝ (B x) x := by
  rw [← diagonal work]
  exact TrialBounds.threshold closed _ (test x)

theorem stable_of_lower (work : conservative B W)
    (lower : BddBelow (range fun x => W x - W 0)) : Stable B := by
  refine ⟨symmetric work, fun x => ?_⟩
  rw [← diagonal work]
  refine (TrialBounds.lower_iff (f := fun y => W y - W 0) ?_).mp lower x
  intro y n
  refine ⟨Real.sqrt n • y,?_⟩
  rw [diagonal work,diagonal work y,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]

variable [FiniteDimensional ℝ E]

theorem equation_iff (h : Stable B) (test : calibrated B F)
    (x y : Massive B) {z : ℝ} (hz : 0 ≤ z) :
    F (z * ((sector B h).d/2)) y = x ↔ (sector B h).solves x z y := by
  rw [kinetic test (mul_nonneg hz (half_pos (sector B h).positive).le),sub_eq_iff_eq_add]
  unfold Gap.solves
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem response (h : Stable B) (test : calibrated B F)
    (x : Massive B) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    let H := sector B h
    (∃! y : Massive B, F (z * (H.d/2)) y = x) ∧
    HasSum (fun n : ℕ => z^n • H.term x n) (H.response x z) ∧
    F (z * (H.d/2)) (H.response x z) = x := by
  dsimp only
  simp only [equation_iff h test _ _ hz.1]
  exact ⟨(sector B h).eliminate x hz, ((sector B h).converges x hz).hasSum,
    (sector B h).equation x hz⟩
end WorkReadings
end
end Theory
