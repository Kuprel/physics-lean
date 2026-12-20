import math.EventAxisSource
import math.EventAxisDepth
import math.EventHaloSurvey

/-!
# Countable single-flash surveys exist, even with one orbit left out

Use rational labels for an explicit realization. A separate
construction realizes the optional small double rotations.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)

def pairs (d : ℝ) : Pairs := U.counterPair F h 1 (2*π-d)
theorem records {d : ℝ} (a : d ∈ Icc (0:ℝ) (2*π)) : Recorded (pairs U F h d) U F d :=
  ⟨h,a,fun _ => ⟨1,Normal.aligned_one,rfl⟩⟩

def step (n : ℕ) := 1 / ((n:ℝ)+1)
def runs : Runs := ⟨pairs U F h 0,fun n => pairs U F h (step n),
  fun n => pairs U F h (2*step n)⟩

def sweep : Sweep (runs U F h) U F where
  step := step
  pos _ := by unfold step; positivity
  small := tendsto_one_div_add_atTop_nhds_zero_nat
  zero := records U F h ⟨le_rfl,by positivity⟩
  one n := by
    apply records
    have k : step n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    exact ⟨by unfold step; positivity,by linarith [pi_gt_three]⟩
  two n := by
    apply records
    have k : step n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    exact ⟨by unfold step; positivity,by linarith [pi_gt_three]⟩

theorem available (n : U.Dominant) (x : ℝ) :
    ∃ (P : Clocks.Index G.p x → Pairs) (f : Survey P U),
      (∀ i, (f.flash i).s = F.s) ∧ (∀ i, location P i ≠ x) := by
  let J := Clocks.Index G.p x
  let B (i : J) : Flash G :=
    ⟨F.s,√(i.val:ℝ),F.inner,F.below,sqrt_lt_sqrt G.p_pos.le i.property.1⟩
  have e (i : J) : (B i).x = (i.val:ℝ) := sq_sqrt (G.p_pos.trans i.property.1).le
  let P (i : J) := pairs U (B i) (U.allows n _) 0
  have w (a b : ℝ) (l : G.p ≤ a) (m : a < b) : ∃ i, (B i).x ∈ Ioo a b := by
    obtain ⟨i,k⟩ := Clocks.cover _ x _ _ l m
    exact ⟨i,by rwa [e]⟩
  let f : Survey P U := ⟨B,fun i => records U _ _ ⟨le_rfl,by positivity⟩,w,fun _ _ => rfl⟩
  refine ⟨P,f,fun _ => rfl,fun i => ?_⟩
  rw [f.locate]
  change (B i).x ≠ x
  rw [e]
  exact i.property.2

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
