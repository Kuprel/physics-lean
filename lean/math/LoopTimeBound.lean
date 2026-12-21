import math.LoopSpatialLimit

/-!
# A three-time bound suffices at each radius

The diagonal estimates need only an upper bound on the midpoint
defect along the time axis. The two spatial increments have limits
even when the midpoint defect itself oscillates.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {G : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {R : ℕ} {F : ℝ}

def defect (G : ℝ → ℝ → ℝ) (R T : ℕ) :=
  G R (shifted (-6) T) + G R (shifted 6 T) - 2 * G R T

def BoundedTime (G : ℝ → ℝ → ℝ) (R : ℕ) :=
  ∃ C : ℝ, ∀ᶠ T in atTop, defect G R T ≤ C

def CornersBounded (H : ℕ → ℝ → ℝ → ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T in atTop, wideMain (H T) < 2*B ∧ wideSide (H T) < 2*B

theorem corners_bounded (p : Potential G V) (d : ConvexRows G)
    (r : 0 < R) (g : HasDerivAt V F R) (b : BoundedTime G R) :
    CornersBounded (fun T => offset G R T (stretch T)) := by
  obtain ⟨C,c⟩ := b
  have f := spatial_limit p d r g
  have m := (f (-6) (-6) (by norm_num)).add (f 6 6 (by norm_num))
  have s := (f (-6) 6 (by norm_num)).add (f 6 (-6) (by norm_num))
  let B := |C|+72*|F|+1
  have h : -F*(-6)*(12 + -6)+ -F*6*(12+6) < 2*B-C := by
    unfold B
    linarith [abs_nonneg C,abs_nonneg F,le_abs_self C,neg_le_abs F]
  have k : -F*(-6)*(12+6)+ -F*6*(12 + -6) < 2*B-C := by
    unfold B
    linarith [abs_nonneg C,abs_nonneg F,le_abs_self C,le_abs_self F]
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [c,m.eventually (gt_mem_nhds h),s.eventually (gt_mem_nhds k)] with T a i j
  have z : offset G R T (stretch T) 0 0 = G R T := by simp [offset]
  unfold wideMain wideSide
  rw [z]
  unfold difference at i j
  unfold defect at a
  constructor
  · linarith only [a,i]
  linarith only [a,j]

end
end Theory.LoopBounds
