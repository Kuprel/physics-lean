import math.EventSurveyBounds

/-!
# The six-record data with forty parts per million of relative error

The allowances apply to both entries of every tangent line and to
the squared sine of the first angular radius. They do not refer to
raw probability errors or to an angle measured in degrees.
-/
namespace Theory.EventGeometry.Spherical.Forty
noncomputable section

def err : ℝ := 1/25000

def first : Triple where
  left := Window.around err (1000/205379) (29/59)
  mid := Window.around err (1/216) (1/2)
  right := Window.around err (1000/226981) (31/61)

def second : Triple where
  left := Window.around err (1000/1685159) (89/119)
  mid := Window.around err (1/1728) (3/4)
  right := Window.around err (1000/1771561) (91/121)

def source : Band := Band.relative err (3/7)

set_option maxHeartbeats 1600000 in
theorem ready : Ready first second source := by
  norm_num [Ready,Triple.Separated,Triple.barrier,Triple.location,Window.Before,
    Window.cut,first,second,source,Window.around,err,Band.relative,Band.Pos,
    Band.minus,Band.plus,Band.ratio,Band.times]

set_option maxHeartbeats 1600000 in
theorem limits {y : ℝ} (h : (forecastBand first second source).Holds y) :
    0.134416 < y ∧ y < 0.151844 := by
  norm_num [forecastBand,Triple.angle,Triple.barrier,Triple.location,Window.cut,
    first,second,source,Window.around,err,Band.relative,Band.Holds,Band.minus,
    Band.plus,Band.ratio,Band.times] at h
  constructor <;> linarith only [h]

end
end Theory.EventGeometry.Spherical.Forty
