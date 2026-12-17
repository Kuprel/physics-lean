import FromAxioms.SharpBoost
import FromAxioms.TimeDecay

/-!
# Parallel real sections of the ordered tube

A fixed positive depth gives a common complex neighborhood for moving
one time at a time. The radius is independent of all real coordinates.
-/
namespace FromAxioms.TimePlane
open Filter Topology Metric Complex Function
open SharpAnalytic (tube change)
open TimeGaps (Points gaps previous)
open SectionDecay (Times)
open FiniteTube (axis)
noncomputable section
variable {k : ℕ} {s r : Times k}

def place (r s : Times k) : Points k := fun i => (r i:ℂ) - s i * I

theorem place_cont : Continuous (fun x : Times k × Times k => place x.1 x.2) := by
  apply continuous_pi
  intro i
  unfold place
  fun_prop

@[simp] theorem re (r s : Times k) (i : Fin k) : (place r s i).re = r i := by simp [place]
@[simp] theorem im (r s : Times k) (i : Fin k) : (place r s i).im = -s i := by simp [place]

theorem horizontal (p : axis s ∈ tube k) (r : Times k) : place r s ∈ tube k :=
  SharpLine.same_im p fun i => by simp [axis]

theorem gap_im {z u : Points k} (e : ∀ i, (z i).im = (u i).im) (i : Fin k) :
    (gaps 0 z i).im = (gaps 0 u i).im := by
  unfold gaps previous
  split_ifs <;> simp only [sub_im,e]

theorem norm_gaps (z : Points k) : ‖gaps 0 z‖ ≤ 2*‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [gaps,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) ?_)
  unfold previous
  split_ifs
  · exact norm_le_pi_norm z _
  simp

theorem norm_place (r s : Times k) : ‖place r s‖ ≤ ‖r‖+‖s‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [place]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real]
  exact add_le_add (norm_le_pi_norm r i) (norm_le_pi_norm s i)

theorem norm_change (z : Points k) (i : Fin k) (w : ℂ) :
    ‖change z i w‖ ≤ ‖z‖ + ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases p : j = i
  · subst j
    rw [change,update_self]
    exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm _ _) le_rfl)
  rw [change,update_of_ne p]
  exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem norm_bound (r s : Times k) (i : Fin k) {w : ℂ} (p : ‖w‖ ≤ 1) :
    1+‖gaps 0 (change (place r s) i w)‖ ≤ (3+2*‖s‖)*(1+‖r‖) := by
  linarith only [norm_gaps (change (place r s) i w),norm_change (place r s) i w,
    norm_place r s,p,norm_nonneg r,mul_nonneg (norm_nonneg s) (norm_nonneg r)]

theorem neighborhood (p : axis s ∈ tube k) (i : Fin k) :
    ∃ a y : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < y ∧ y ≤ 1 ∧
      ∀ r : Times k, ∀ w ∈ closedBall (0:ℂ) a, ∀ j,
        y ≤ -(gaps 0 (change (place r s) i w) j).im := by
  obtain ⟨y,h,u,l⟩ := FiniteTube.depth (show gaps 0 (axis s) ∈ HeatWords.domain (Fin k) from p)
  have c : Continuous (fun w => gaps 0 (change (axis s) i w)) :=
    (SharpAnalytic.linear k).continuous.comp ((SharpAnalytic.change_diff i).continuous.comp
      (continuous_const.prodMk continuous_id))
  have b : ∀ᶠ w in 𝓝 (0:ℂ), ∀ j, y < -(gaps 0 (change (axis s) i w) j).im :=
    eventually_all.mpr fun j => (((continuous_im.comp ((continuous_apply j).comp c)).neg).tendsto
      0).eventually_const_lt (by
        change y < -(gaps 0 (change (axis s) i 0) j).im
        rw [SharpAnalytic.change_zero]
        exact l j)
  obtain ⟨a,h₁,h₂⟩ := nhds_basis_closedBall.mem_iff.mp b
  refine ⟨min a 1,y,lt_min h₁ zero_lt_one,min_le_right _ _,h,u,fun r w hw j => ?_⟩
  have e (m : Fin k) : (change (place r s) i w m).im = (change (axis s) i w m).im := by
    by_cases d : m = i
    · subst m; simp [change,axis]
    simp [change,axis,d]
  rw [gap_im e]
  exact (h₂ (closedBall_subset_closedBall (min_le_left _ _) hw) j).le

theorem move (r s : Times k) (i : Fin k) (x : ℝ) :
    place (update r i x) s = SharpAnalytic.slide (place r s) i 1 (r i) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [place,SharpAnalytic.slide,change,update_self]
    ring
  simp only [place,SharpAnalytic.slide,change,update_of_ne h]

theorem positions (r : Times k) (y : ℝ) :
    place r (y • TimeGaps.speed) = TimeGaps.positions r y := by
  funext i
  simp only [TimeGaps.positions,TimeGaps.line,Pi.smul_apply,smul_eq_mul,place,ofReal_mul]
  ring

theorem vertical {y : ℝ} (h : 0 < y) : axis (y • TimeGaps.speed (k := k)) ∈ tube k := by
  have e : axis (y • TimeGaps.speed (k := k)) = place 0 (y • TimeGaps.speed) := by
    funext i; simp [axis,place]
  rw [e,positions]
  exact TimeGaps.below _ h

end
end FromAxioms.TimePlane
