import math.EventPhasePrecision
import math.EventAxisPath

/-!
# Two long gates give both components of an accumulated phase

A long gate runs from the radial arrival to the selected image.
Two consecutive long gates and the short gap between their ends
determine the sine as well as the cosine of the first accumulated
phase. This step does not ask for a winding number of the probe.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open JacobiEvolution.Coupled

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def accumulated (U : Factor G) (F : Flash G) (j : ℕ) :=
  ∑ i ∈ Finset.range j, U.against F (2*π) i

def read (U : Factor G) (F : Flash G) (h : U.small F) (Q : Mat) (j : ℕ) :=
  Normal.gatePair (U.site F h) Q (accumulated U F j)

def Observed (z : Normal.PairRead) (U : Factor G) (F : Flash G) (j : ℕ) :=
  ∃ (h : U.small F) (Q : Mat), Normal.Aligned Q ∧ z = read U F h Q j

def cumulative (p : Pairs) (j : ℕ) := ∑ i ∈ Finset.range j, turn p i
def drift (p : Pairs) (j : ℕ) := j*turn p j-cumulative p j

def quadrature (gate left right : Normal.PairRead) :=
  (Normal.cosine left*cos (Normal.phase gate)-Normal.cosine right)/sin (Normal.phase gate)

def contrast (gate left right : Normal.PairRead) (j : ℕ) :=
  cos (j*Normal.phase gate)*Normal.cosine left +
  sin (j*Normal.phase gate)*quadrature gate left right

def decode (gate left right : Normal.PairRead) (j : ℕ) := arccos (contrast gate left right j)

variable {a b : Normal.PairRead} {j : ℕ}

theorem from_start (h : Recorded p U F 0) (k : Observed a U F j) :
    Normal.cosine a = cos (cumulative p j) := by
  obtain ⟨s,Q,o,rfl⟩ := k
  rw [read,Normal.cosine_at _ o,U.vertical,accumulated,Finset.mul_sum,cumulative]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [turn,← sub_zero (2*π),← (h.reads i).2.2,← (h.reads i).2.1,Normal.duration]
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr (by
    rw [(h.reads i).2.1]
    exact div_pos F.orbit.ha F.orbit.positive)).ne']

theorem phase_range (h : Recorded p U F 0) (j : ℕ) : turn p j ∈ Ioo (0:ℝ) π := by
  have w := h.half j
  rw [portion,div_lt_iff₀ (by positivity)] at w
  exact ⟨h.phase_pos j,by linarith only [w]⟩

theorem signed (h : Recorded p U F 0) (k : Observed a U F j) (n : Observed b U F (j+1)) :
    quadrature (p j) a b = sin (cumulative p j) := by
  have v := phase_range h j
  have d : cumulative p (j+1) = cumulative p j+turn p j := Finset.sum_range_succ _ _
  rw [quadrature,from_start h k,from_start h n,d,cos_add,← show turn p j = Normal.phase (p j) from rfl,div_eq_iff
    (sin_pos_of_pos_of_lt_pi v.1 v.2).ne']
  ring

theorem relative (h : Recorded p U F 0) (k : Observed a U F j) (n : Observed b U F (j+1)) :
    contrast (p j) a b j = cos (drift p j) := by
  rw [contrast,signed h k n,from_start h k,drift,cos_sub]
  rfl

theorem recovered (h : Recorded p U F 0) (k : Observed a U F j)
    (n : Observed b U F (j+1)) (w : drift p j ≤ π) :
    decode (p j) a b j = drift p j := by
  have x : cumulative p j ≤ ∑ _i ∈ Finset.range j, turn p j :=
    Finset.sum_le_sum fun _ i => h.growth.monotone (Finset.mem_range.mp i).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at x
  rw [decode,relative h k n,arccos_cos (show 0 ≤ drift p j from sub_nonneg.mpr x) w]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
