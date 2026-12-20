import math.EventSpanFrame
import math.EventSpanRadial

/-!
# Two-sided estimates of the radial multiplier

If stations have a common emission radius, subtracting their
optical deficits cancels the entire part of the integral below
both receivers. Monotonicity controls the secant between them.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

def radius (a : Point) := a.1.1
def lapse (a : Point) := a.1.2.1
def factorAt (a : Point) := radius a ^ 2 * (1+√(1-lapse a/radius a ^ 2))
def secant (a b : Point) := (2*π*b.2-2*π*a.2)/(radius b-radius a)
def lower (a b : Point) := factorAt a * secant a b
def upper (a b : Point) := factorAt b * secant a b

variable {G : Exterior} {U : Factor G} {A B : Flash G}

theorem factor_eq (U : Factor G) (F : Flash G) : factorAt (point U F) = size G F.o := by
  change F.o^2*(1+√(1-G.F F.x/G.A G.p/F.o^2)) = _
  rw [size,speed,potential,Optics.limit,inv_pow,sq_sqrt (G.rising _ G.hp.le).le,one_pow,Flash.x]
  congr 4
  ring

theorem angle_eq (U : Factor G) (F : Flash G) :
    2*π*missing U F = U.accumulation F.s F.o := mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)

theorem average (U : Factor G) (h : A.s = B.s) (k : A.o < B.o) :
    ∃ r ∈ Ioo A.o B.o, multiplier U r / size G r = secant (point U A) (point U B) := by
  let f := U.accumulation A.s
  let g (r : ℝ) := multiplier U r / size G r
  have d (x : ℝ) (p : A.o ≤ x) : HasDerivAt f (g x) x :=
    derivative U A.inner (A.outer.trans_le p)
  obtain ⟨r,m,v⟩ := exists_hasDerivAt_eq_slope f g k (fun _ t =>
    (d _ t.1).continuousAt.continuousWithinAt) (fun _ b => d _ b.1.le)
  refine ⟨r,m,v.trans ?_⟩
  change _ = (2*π*missing U B-2*π*missing U A)/(B.o-A.o)
  rw [angle_eq,angle_eq,← h]

theorem estimate (n : mono U) (h : A.s = B.s) (k : A.o < B.o) :
    lower (point U A) (point U B) ≤ multiplier U B.o ∧
      multiplier U A.o ≤ upper (point U A) (point U B) := by
  obtain ⟨r,m,v⟩ := average U h k
  have l := A.outer.trans m.1
  have a := increasing n A.outer l m.1.le
  have b := increasing n l B.outer m.2.le
  have x := grows G A.outer l m.1.le
  have y := grows G l B.outer m.2.le
  have c := div_pos (positive U l) (size_pos G l)
  have e := mul_div_cancel₀ (multiplier U r) (size_pos G l).ne'
  rw [lower,upper,← v,factor_eq,factor_eq]
  exact ⟨(mul_le_mul_of_nonneg_right x c.le).trans (e.le.trans b),
    (a.trans e.ge).trans (mul_le_mul_of_nonneg_right y c.le)⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
