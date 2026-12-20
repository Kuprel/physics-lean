import math.EventClockForecast
import math.EventClockBudget

/-!
# A precision test using only two clocks

No image or reference angle is supplied. The pressure bound trades
a physical assumption for a reduction in the required observations.
Both clocks have a relative allowance of forty parts per million
on their decoded slopes and intercepts.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

namespace Forty

def matter : Band := ⟨0,0.0000154⟩
def peakBand : Band := ⟨0.03703,0.03744⟩

theorem clear : first.mid.Clear matter peakBand ∧ second.mid.Clear matter peakBand := by
  norm_num [Window.Clear,first,second,matter,peakBand,Window.around,
    Band.Pos,Band.minus,Band.relative,err]

theorem near_angle {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (h : (first.mid.optic matter peakBand).Holds (sin α^2)) :
    40.58 < degrees α ∧ degrees α < 40.94 := by
  norm_num [Window.optic,first,matter,peakBand,Window.around,Band.point,Band.Holds,
    Band.relative,Band.times,Band.plus,Band.ratio,Band.minus,err] at h
  exact degree_interval (a:=0.42325) (b:=0.42920) p
    ⟨by linarith only [h],by linarith only [h]⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

theorem far_angle {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (h : (second.mid.optic matter peakBand).Holds (sin α^2)) :
    22.07 < degrees α ∧ degrees α < 22.32 := by
  norm_num [Window.optic,second,matter,peakBand,Window.around,Band.point,Band.Holds,
    Band.relative,Band.times,Band.plus,Band.ratio,Band.minus,err] at h
  exact degree_interval (a:=0.14126) (b:=0.14419) p
    ⟨by linarith only [h],by linarith only [h]⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

theorem trial {p q : Snapshot} (a : first.mid.Covers p) (b : second.mid.Covers q) :
    3*30*slope p ≤ 1-intercept p ∧
    30*(1-intercept p-30*slope p)^2 < 3.958 ∧ spread p q ≤ 0.554 := by
  have m := a.bounds clear.1.1 clear.1.2.2.1.le
  have n := b.bounds clear.2.1 clear.2.2.2.1.le
  have v := a.1
  have u := a.2
  have w := b.1
  norm_num [first,second,Window.around,Band.Holds,Band.relative,err,areaLimit] at m n v w u
  have s : 0.00405 < slope p-slope q := by linarith only [v,w]
  refine ⟨by linarith only [v,u],?_,?_⟩
  · have h : 0 ≤ 1-intercept p-30*slope p := by linarith only [v,u]
    have k : 1-intercept p-30*slope p ≤ 0.362 := by linarith only [v,u]
    linarith only [pow_le_pow_left₀ h k 2]
  · rw [spread,div_le_iff₀ (by linarith only [s])]
    linarith only [s,m,n]

end Forty

def AngularRange (pass : Sky → Prop) (l h : ℝ) :=
  ∃ (axis : Sky) (α : ℝ), α ∈ Ioo (0:ℝ) (π/2) ∧
    (∀ y, pass y ↔ cos α ≤ axis.dot y) ∧ l < degrees α ∧ degrees α < h

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

theorem primary_bounds (n : G.Dominant) (a : Forty.first.mid.Covers (P i))
    (b : Forty.second.mid.Covers (P j)) :
    Forty.peakBand.Holds (G.A G.p) ∧ Forty.matter.Holds (f.density i) ∧
    Forty.matter.Holds (f.density j) := by
  obtain ⟨v,h,s⟩ := Forty.area_test a b
  have l : 3.958 < G.h := (mul_lt_mul_iff_right₀ (by positivity : 0 < 4*π)).mp
    (f.area_interval n v h).1
  obtain ⟨j₁,j₂,j₃⟩ := Forty.trial a b
  have w := f.further n.1.1 _ j₁ (j₂.trans l)
  obtain ⟨d₁,d₂⟩ := f.density_range n v (by norm_num : (0:ℝ) < 30) w.le j₃
  have d (x : ℝ) (k : (Band.mk 0 (3*0.554/(4*30^3))).Holds x) :
      Forty.matter.Holds x := ⟨k.1,k.2.trans (by norm_num [Forty.matter])⟩
  have peak : Forty.peakBand.Holds (G.A G.p) := by
    obtain ⟨c,e⟩ := f.peak_range n.1.1 i
    have p : 0 < size (P i) := by
      rw [f.size_eq]
      exact G.hh.trans_le (G.bound n.1.1 (f.outer i))
    refine ⟨le_trans ?_ c,e.trans ?_⟩
    · change 0.03703 ≤ 4/(27*size (P i))
      rw [le_div_iff₀ (by positivity)]
      linarith only [s]
    · have x := G.hh
      change 4/(27*G.h) ≤ 0.03744
      rw [div_le_iff₀ (by positivity)]
      linarith only [l]
  exact ⟨peak,d _ d₁,d _ d₂⟩

theorem forty_skies (n : G.Dominant) (a : Forty.first.mid.Covers (P i))
    (b : Forty.second.mid.Covers (P j)) :
    AngularRange (f.sees i) 40.58 40.94 ∧ AngularRange (f.sees j) 22.07 22.32 := by
  obtain ⟨peak,h,k⟩ := f.primary_bounds n a b
  have c := f.optical_band a h peak Forty.clear.1
  have e := f.optical_band b k peak Forty.clear.2
  obtain ⟨x,α,p,u,m⟩ := f.observed i
  obtain ⟨y,β,q,r,t⟩ := f.observed j
  rw [← u] at c
  rw [← r] at e
  exact ⟨⟨x,α,p,m,Forty.near_angle p c⟩,⟨y,β,q,t,Forty.far_angle q e⟩⟩

theorem two_clock_test (n : G.Dominant)
    {x : Reading Forty.first.mid} {y : Reading Forty.second.mid}
    (a : x.Matches (P i)) (b : y.Matches (P j)) :
    (4*π*3.958 < G.area ∧ G.area < 4*π*4.000641) ∧
    AngularRange (f.sees i) 40.58 40.94 ∧ AngularRange (f.sees j) 22.07 22.32 :=
  ⟨f.area_from_tables n a b,f.forty_skies n (f.covers_record a) (f.covers_record b)⟩

end Fits
end
end Theory.EventGeometry.Spherical
