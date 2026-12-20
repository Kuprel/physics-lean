import math.JacobiWarp
import math.JacobiDecoder

/-!
# A pair of indistinguishable launches

The flat run and a run obtained by a polynomial change of time share
a report. They differ in launch curvature by 3(h+ε/h²)/1000.
The ambiguity remains at ε = 0 with the observation time fixed.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

variable {h ε : ℝ}

def flat (hh : 0 < h) : Run h where
  K _ := 0
  A _ := 1
  B s := s
  v _ := 0
  w _ := 1
  t := h
  time := ⟨le_rfl,by linarith⟩
  start := ⟨rfl,rfl,rfl,rfl⟩
  bounded := by intros; norm_num
  variation := by intros; simp
  motion := by
    intro s _
    simp only [neg_zero,zero_mul]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_id' _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

def observation (h : ℝ) : Report := (1+h^2,1+h^2+1+2*h)

theorem flat_report (hh : 0 < h) (he : 0 ≤ ε) : (flat hh).reports ε (observation h) := by
  simp [Run.reports,flat,observation,he]

theorem endpoint_A (hh : 0 < h) (he : 0 ≤ ε) :
    let f := warp h (h+ε/h^2)
    0 ≤ f.A h ∧ f.A h ≤ 1 ∧ |1-f.A h| ≤ 3*ε/1000 ∧ |1-f.A h^2| ≤ 3*ε/1000 := by
  intro f
  have e : f.q h = 1+3*ε/1000 := (endpoint hh ε).2
  have q : 0 < f.q h := by rw [e]; positivity
  have p : 0 < f.A h := by unfold Curve.A; positivity
  have z : f.A h^2*(1+3*ε/1000) = 1 := by
    rw [f.A_sq q,← e,inv_mul_cancel₀ q.ne']
  have b : f.A h ^ 2 ≤ 1 := by linarith [mul_nonneg (sq_nonneg (f.A h)) he]
  have u : f.A h ≤ 1 := by nlinarith
  have l : 1-3*ε/1000 ≤ f.A h ^ 2 := by linarith [mul_le_mul_of_nonneg_right b he]
  refine ⟨p.le,u,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr b)]
  linarith

theorem endpoint_B (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    let f := warp h (h+ε/h^2)
    0 ≤ f.B h ∧ f.B h ≤ 1 ∧ |h-f.B h| ≤ 4*ε/1000 := by
  intro f
  obtain ⟨a,u,l,_⟩ := endpoint_A hh he.1
  change 0 ≤ f.A h at a
  change f.A h ≤ 1 at u
  change |1-f.A h| ≤ 3*ε/1000 at l
  have e : f.B h = (h+h*ε/1000)*f.A h := by
    rw [Curve.B, show f.φ h = h+h*ε/1000 from (endpoint hh ε).1]
  have p := he.1
  have b : ε ≤ 1 := by nlinarith [he.2]
  have t : h*ε ≤ h := mul_le_of_le_one_right hh.le b
  have n : h ≤ 1 := by linarith
  have g : h*ε ≤ ε := mul_le_of_le_one_left p n
  have r : f.B h ≤ h+h*ε/1000 := by rw [e]; exact mul_le_of_le_one_right (by positivity) u
  refine ⟨by rw [e]; positivity,by linarith,?_⟩
  rw [abs_le]
  have z := mul_le_mul_of_nonneg_left (abs_le.mp l).2 hh.le
  have k : h*f.A h ≤ f.B h := by rw [e]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) a
  constructor <;> linarith

theorem altered_report (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    (altered hh hi he).reports ε (observation h) := by
  let f := warp h (h+ε/h^2)
  have a : |1-f.A h^2| ≤ 3*ε/1000 := (endpoint_A hh he.1).2.2.2
  have b : 0 ≤ f.B h ∧ f.B h ≤ 1 ∧ |h-f.B h| ≤ 4*ε/1000 := endpoint_B hh hi he
  have p := he.1
  have k : |h^2-f.B h^2| ≤ 8*ε/1000 := by
    have w : |h+f.B h| ≤ 2 := abs_le.mpr ⟨by linarith [b.1],by linarith [b.2.1]⟩
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul w b.2.2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  change |1+h^2-(f.A h^2+f.B h^2)| ≤ ε ∧
    |1+h^2+1+2*h-(f.A h^2+f.B h^2+1+2*f.B h)| ≤ ε
  obtain ⟨l,m⟩ := abs_le.mp a
  obtain ⟨u,v⟩ := abs_le.mp k
  obtain ⟨e,r⟩ := abs_le.mp b.2.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem impossible (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2))
    {R : ℝ} (hr : 2*R < 3*(h+ε/h^2)/1000) : ¬succeeds h ε R := by
  rintro ⟨g,k⟩
  have x := flat_report hh he.1
  have y := altered_report hh hi he
  have a := k _ _ _ _ x x
  have b := k _ _ _ _ x y
  have z : density (flat hh) (flat hh) = 0 := by simp [density,flat]
  have w : density (flat hh) (altered hh hi he) = 3*(h+ε/h^2)/1000 := by
    simp only [density,flat,altered,launch,mul_zero,sub_zero]
  rw [z,sub_zero,abs_le] at a
  rw [w,abs_le] at b
  linarith

theorem solution : UnsolvedTargets.movingClockDensity := by
  intro h hh hi ε he r
  have p := he.1
  have u : 0 ≤ ε/h^2 := by positivity
  constructor
  · obtain ⟨g,e⟩ := guarantee hh hi he
    exact ⟨g,fun a b x y k l => (e a b x y k l).trans (by unfold r; linarith)⟩
  exact impossible hh hi he (by unfold r; linarith)

end
end Theory.JacobiBounds
