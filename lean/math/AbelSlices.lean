import math.AbelPlane

/-!
# Spatial slices of a difference

For a bounded range of the other coordinate, a single integrable
difference dominates every slice. This gives continuity of the
one-dimensional integral throughout the line.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
def line (F : ℝ → ℝ) (t : ℝ) := ∫ x, F (radius t x)

def sectionAt (F : ℝ → ℝ) (a b y x : ℝ) := diff F a b (radius y x)

def scan (F : ℝ → ℝ) (a b y : ℝ) := ∫ x, sectionAt F a b y x

theorem section_eq (F : ℝ → ℝ) (a b y : ℝ) :
    sectionAt F a b y = diff F (radius a y) (radius b y) := by
  funext x
  rw [sectionAt,diff,diff,collapse,collapse]

theorem scan_even (F : ℝ → ℝ) (a b y : ℝ) : scan F a b |y| = scan F a b y := by
  rw [scan,scan,section_eq,section_eq,even,even]

variable {F : ℝ → ℝ} {a b : ℝ} (c : Profile F)
include c

theorem Profile.section_finite (p : 0 < a) (l : a ≤ b) (y : ℝ) :
    Integrable (sectionAt F a b y) := by
  rw [section_eq]
  exact c.integrable_diff (positive p y) (increasing p.le l y)

theorem Profile.section_cont (p : 0 < a) (l : a ≤ b) (y : ℝ) :
    Continuous (sectionAt F a b y) := by
  rw [section_eq]
  exact c.drop_cont (positive p y) (positive (p.trans_le l) y)

theorem Profile.section_le (p : 0 < a) (l : a ≤ b) {R y : ℝ} (e : |y| ≤ R) (x : ℝ) :
    ‖sectionAt F a b y x‖ ≤ diff F a (radius b R) x := by
  have q := p.trans_le l
  rw [sectionAt,Real.norm_of_nonneg (c.drop_pos p l _),diff,diff,
    ← collapse,← collapse]
  have k : radius b y ≤ radius b R := by
    rw [← even b y,comm b |y|,comm b R]
    exact increasing (abs_nonneg _) e _
  exact sub_le_sub
    (c.anti (positive p x) (positive (positive p y) x) (increasing p.le (time_le a y) x))
    (c.anti (positive (positive q y) x) (positive (positive q R) x)
      (increasing (positive q y).le k x))

theorem Profile.scan_cont (p : 0 < a) (l : a ≤ b) : Continuous (scan F a b) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  let R := |y|+1
  have m : ∀ᶠ z : ℝ in 𝓝 y, |z| ≤ R :=
    (continuous_abs.tendsto y).eventually (ge_mem_nhds (lt_add_one _))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun z => (c.section_cont p l z).aestronglyMeasurable)
    (m.mono fun z h => ae_of_all _ (c.section_le p l h))
    (c.integrable_diff p (l.trans (time_le _ R))) ?_
  apply ae_of_all
  intro x
  have h : Continuous (fun z => diff F a b (radius z x)) :=
    (c.drop_cont p (p.trans_le l)).comp (by unfold radius; fun_prop)
  exact h.tendsto _

theorem Profile.scan_finite (p : 0 < a) (l : a ≤ b) :
    Integrable (scan F a b) := (c.double p l).1.integral_prod_left

theorem Profile.scan_eq (p : 0 < a) (l : a ≤ b) :
    (∫ y, scan F a b y) = 2 * Real.pi * ∫ u in a..b, u * F u := by
  obtain ⟨i,e⟩ := c.double p l
  exact (integral_prod _ i).symm.trans e

end
end Theory.RadialTrace
