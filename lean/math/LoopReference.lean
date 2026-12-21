import math.LoopNormalize
import math.LoopConvexity

/-!
# The rational test with a prescribed normalization

A common choice of three reference loops works whenever any affine
subtraction gives convergence. The argument applies to the cutoff
limit at fixed period and then to the infinite-volume values.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set UnsolvedTargets.Infrared
variable {p : Loops} {c : ℕ → ℕ → Counter} {L : ℕ → ℕ → ℕ}

theorem Layout.reference_fixed (a : Layout p L) (r : RationalLimits p c) (K : ℕ) :
    ∀ᶠ v in atTop, rationalValues atTop p.denominator (normalized p (calibrate p) v) K := by
  filter_upwards [r.fixed (K+3)] with v e
  have b : (2:ℝ) < ((K+3:ℕ):ℝ) := by exact_mod_cast show 2 < K+3 by omega
  have h : (K:ℝ) ≤ ((K+3:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right K 3
  unfold normalized at e ⊢
  unfold calibrate
  exact rationalValues.reference_limits (f:=logTable p v) (c:=c v) a.fine e b h

theorem Layout.reference_boxes (a : Layout p L) (r : RationalLimits p c)
    {K : ℕ} (b : (2:ℝ) < K) : rationalValues boxes (fun w => p.denominator w.2)
      (fun w => normalized p (calibrate p) w.1 w.2) K := by
  have e := r.box_values K
  unfold normalized at e ⊢
  unfold calibrate
  exact rationalValues.reference_limits (l:=boxes) (d:=fun w => p.denominator w.2)
    (f:=fun w => logTable p w.1 w.2) (c:=fun w => c w.1 w.2)
    a.fine_boxes e b le_rfl

theorem Layout.canonical (a : Layout p L) (r : RationalLimits p c) :
    RationalLimits p (calibrate p) := by
  refine ⟨a.reference_fixed r,?_⟩
  intro x y hx hy
  obtain ⟨K,k⟩ := exists_nat_gt (max 2 (max (x:ℝ) (y:ℝ)))
  have b : (2:ℝ) < K := (le_max_left _ _).trans_lt k
  have z := (le_max_right _ _).trans_lt k
  have u : (x:ℝ) ∈ Ioo 0 (K:ℝ) := ⟨hx,(le_max_left _ _).trans_lt z⟩
  have v : (y:ℝ) ∈ Ioo 0 (K:ℝ) := ⟨hy,(le_max_right _ _).trans_lt z⟩
  obtain ⟨w,t⟩ := a.reference_boxes r b x y u v
  have f : ∀ᶠ n in atTop, ∃ s, Tendsto (rounded p (calibrate p) x y n) atTop (𝓝 s) :=
    (a.reference_fixed r K).mono fun _ g => g x y u v
  exact ⟨w,IteratedReadings.recover (f:=rounded p (calibrate p) x y) (z:=w) f t⟩

theorem Layout.canonical_iff (a : Layout p L) :
    RationalLimits p (calibrate p) ↔ ∃ c, RationalLimits p c :=
  ⟨fun r => ⟨_,r⟩,fun ⟨_,r⟩ => a.canonical r⟩

end
end Theory.LoopBounds
