import math.EventTwinBounds

/-!
# Distinct angular predictions at the same clock

The one-orbit ambiguity survives the dominant energy inequalities.
The two angular predictions here are for the observer moving with
the clock. Their size differs even after forgetting the cap axis.
-/
namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Orbital

def aperture (G : Exterior) (x : ℝ) := G.Q x/(x*(G.A G.p-G.A x))

theorem comparison :
    0.3737 ≤ aperture model 27 ∧ aperture model 27 ≤ 0.374 ∧ aperture vacuum 36 = 3/7 := by
  have e : model.Q 27 = 1/2 := (model.site_q outside).symm.trans twin_q
  have w : model.A 27 = 1/216 := invariants.1
  have k := peak_range
  have v : 0 < 27*(model.A model.p-1/216) := by linarith only [k.1]
  rw [aperture,e,w,le_div_iff₀ v,div_le_iff₀ v]
  exact ⟨by linarith only [k.2],by linarith only [k.1],by norm_num [aperture,Exterior.Q,vacuum]⟩

theorem two_angles :
    AngularRange (model.Pass 27 localA.rider) 37.68 37.71 ∧
    AngularRange (vacuum.Pass 36 localB.rider) 40.89 40.91 := by
  obtain ⟨x,α,p,h,c⟩ := model.moving outside
  obtain ⟨y,β,q,g,d⟩ := examples.2.2.1
  refine ⟨⟨x,α,p,c,?_⟩,⟨y,β,q,d,?_⟩⟩
  · exact degree_interval (a:=0.3737) (b:=0.374) p
      (by rw [h]; exact ⟨comparison.1,comparison.2.1⟩) (by norm_num)
      (by norm_num [lowTest]) (by norm_num [highTest])
  · exact degree_interval q ⟨g.ge,g.le⟩ (by norm_num)
      (by norm_num [lowTest]) (by norm_num [highTest])

theorem no_light_decoder :
    ¬∃ d : (Mat → ℝ → Snapshot) → ℝ, ∀ G : Exterior, G.Dominant →
      ∀ (x : ℝ) (w : G.p < x), d (history (G.site x w)) = aperture G x := by
  rintro ⟨d,h⟩
  have e : d (history localA) = aperture model 27 := h model dominant 27 outside
  have k : d (history localB) = aperture vacuum 36 := h vacuum vacuum_dominant 36 _
  rw [same,k,comparison.2.2] at e
  linarith only [e,comparison.2.1]

/-- A quantitative lower bound for the worst error of *any* area rule. -/
theorem area_error (d : (Mat → ℝ → Snapshot) → ℝ) :
    ∃ (G : Exterior) (_ : G.Dominant) (x : ℝ) (w : G.p < x),
      0.223 * G.area < |d (history (G.site x w)) - G.area| := by
  by_cases h : 0.223*vacuum.area < |d (history localB) - vacuum.area|
  · exact ⟨vacuum,vacuum_dominant,36,by norm_num [vacuum],h⟩
  refine ⟨model,dominant,27,outside,?_⟩
  change 0.223*model.area < |d (history localA) - model.area|
  rw [same]
  have e := (abs_le.mp (not_lt.mp h)).1
  have v : 0 < vacuum.area := by rw [vacuum_area]; positivity
  exact lt_of_lt_of_le (by linarith only [v,e,fraction.2]) (le_abs_self _)

end
end Theory.EventGeometry.Spherical.Twin
