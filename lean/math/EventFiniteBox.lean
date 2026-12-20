import math.EventFiniteChoice

/-!
# A finite certificate for membership in an open set of geometries

The variables in the intermediate triple are the local vertical
label, squared radius, and squared relative rate. Only the two
selected probability pairs at each station enter the certificate.
No prior relation between their emission locations is required.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology

abbrev Triple := ℝ × ℝ × ℝ

def state {G : Exterior} (F : Flash G) : Triple := (G.label F.x,F.x,power F)

def display (d : Triple) : Triple :=
  (√d.2.1,(d.1+d.2.1)/d.2.2,d.1/(d.2.1*(d.2.2-1)))

def result {G : Exterior} (F : Flash G) : Triple :=
  (F.o,G.F F.x/G.A G.p,F.shadow)

theorem exact_result {G : Exterior} (F : Flash G) : display (state F) = result F := by
  have b := exact_line F F.x
  rw [G.contact] at b
  exact Prod.ext (sqrt_sq (radial_pos (F.inner.trans F.span)).le)
    (Prod.ext b (exact_sky F).symm)

theorem display_cont {G : Exterior} (F : Flash G) : ContinuousAt display (state F) := by
  have a : (state F).2.1 ≠ 0 := (G.p_pos.trans F.above).ne'
  have c : (state F).2.2 ≠ 0 := (zero_lt_one.trans (above_one F)).ne'
  have d : (state F).2.2 - 1 ≠ 0 := (sub_pos.mpr (above_one F)).ne'
  unfold display
  fun_prop (disch := first | assumption | exact mul_ne_zero a d)

structure Box where
  zl : ℝ
  zh : ℝ
  xl : ℝ
  xh : ℝ
  vl : ℝ
  vh : ℝ

def Box.region (b : Box) : Set Triple :=
  Ioo b.zl b.zh ×ˢ Ioo b.xl b.xh ×ˢ Ioo b.vl b.vh

def Box.accepts (d : Box) (a b c : Bounds) :=
  1 < a.bottom ∧ 1 < b.bottom ∧ 1 < c.bottom ∧
  separates a b c d.xl d.xh ∧ b.low ∈ Ioo d.zl d.zh ∧
    d.vl < b.bottom ∧ b.top < d.vh

abbrev Data := Mark × Mark × Mark

def extract (p q r : Pairs) (j : ℕ) : Data := (sample p j,sample q j,sample r j)
def check (d : Box) (j : ℕ) (z : Data) :=
  0 < j ∧ d.accepts (compute z.1 j) (compute z.2.1 j) (compute z.2.2 j)

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {p q r : Pairs} {d : Box}

theorem sound (a : Recorded p U A 0) (b : Recorded q U B 0) (c : Recorded r U C 0)
    {j : ℕ} (e : check d j (extract p q r j)) :
    A.x < B.x ∧ B.x < C.x ∧ state B ∈ d.region := by
  change 0 < j ∧ d.accepts (measured p j) (measured q j) (measured r j) at e
  obtain ⟨k,l,m,n,w,x,v,y⟩ := e
  have z := tight b k m.le
  obtain ⟨i,f,t⟩ := interval (tight a k l.le) z (tight c k n.le) w
  rw [reduced b] at x
  exact ⟨i,f,x,t,v.trans z.2.1.1,z.2.1.2.trans y⟩

theorem sufficient (a : Recorded p U A 0) (b : Recorded q U B 0) (c : Recorded r U C 0)
    (h : state B ∈ d.region) (u : 0 < d.xl) (k : A.x ∈ Ioo d.xl B.x)
    (m : C.x ∈ Ioo B.x d.xh) :
    ∀ᶠ j in atTop, check d j (extract p q r j) := by
  have v : d.vl < power B := h.2.2.1
  have w : power B < d.vh := h.2.2.2
  filter_upwards [eventually_gt_atTop 0,eventually_tight a,eventually_tight b,eventually_tight c,
    encloses a b c u.le k.1 k.2 m.1 m.2,(bottom_limit b).eventually_const_lt v,
    (top_limit b).eventually_lt_const w] with j i l t n z o s
  refine ⟨i,l.2,t.2,n.2,z,?_,o,s⟩
  change (measured q j).low ∈ _
  rw [reduced b]
  exact h.1

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
