import math.EventFiniteForecast
import math.EventHaloSurvey
import physics.EventFlashExample

/-!
# Twelve probabilities predict a radius and a shadow

Three stations give two comparisons each at the first and 33rd
gaps. No other probabilities are used. The inequalities below allow
an interval of possible values for each inferred phase and label.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

namespace Example

def one : Reading := ⟨32,0.172,0.246445,0.246462,1096.3,1096.37⟩
def two : Reading := ⟨32,0.1666,0.240238,0.240255,1199.975,1200.025⟩
def three : Reading := ⟨32,0.1615,0.234272,0.234289,1309.69,1309.76⟩

variable {G : Exterior} {U : Factor G} {A B C : Flash G}

theorem test1 : one.test 9.3453 9.3496 := by
  norm_num [Reading.test,one,residual]

theorem test2 : two.test 9.997 10.0018 := by
  norm_num [Reading.test,two,residual]

theorem test3 : three.test 10.6783 10.6835 := by
  norm_num [Reading.test,three,residual]

theorem comparison :
    separates (one.band 9.3453 9.3496) (two.band 9.997 10.0018) (three.band 10.6783 10.6835)
      (19.45^2) (20.58^2) := by
  norm_num [separates,below,Reading.band,one,two,three]

theorem prediction (a : one.seen U A) (b : two.seen U B) (c : three.seen U C) :
    A.x < B.x ∧ B.x < C.x ∧ B.o ∈ Ioo (19.45:ℝ) 20.58 ∧
    G.F B.x/G.A G.p ∈ Ioo (157.7:ℝ) 162.5 ∧
    AngularRange (U.receives B.x B.orbit.rider) 34.1 36.5 := by
  obtain ⟨m,n,h,w,f⟩ := forecast (Reading.recovers a test1) (Reading.recovers b test2) (Reading.recovers c test3)
    comparison (by norm_num) (by norm_num [Reading.band,two]) (by norm_num [Reading.band,two])
  have t := radial_pos (B.inner.trans B.span)
  rw [mem_Ioo,Flash.x] at h
  refine ⟨m,n,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · nlinarith only [h.1,t]
  · nlinarith only [h.2,t]
  · exact lt_trans (by norm_num [Reading.band,two]) w.1
  · exact lt_trans w.2 (by norm_num [Reading.band,two])
  obtain ⟨u,α,p,k,s⟩ := B.silhouette
  rw [← U.threshold B.above]
  rw [← k] at f
  exact ⟨u,α,p,s,degree_interval p ⟨f.1.le,f.2.le⟩ (by norm_num)
    (by norm_num [Reading.band,two,lowTest]) (by norm_num [Reading.band,two,highTest])⟩

end Example

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
