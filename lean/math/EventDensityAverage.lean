import math.EventFortyEightErrors

/-!
# A radial average of the effective density

The scaled density equals the derivative of the spherical mass
function in the chosen convention. Dominant energy suffices for
integrability. Its integral on a shell uses just the two endpoints.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology intervalIntegral

def radius (w : Result) := w.1.1
def mass (w : Result) := radius w * (1-w.2)
def change (a b : Result) := mass b - mass a
def mean (a b : Result) := change a b / (radius b - radius a)
def pair (p : Result × Result) := (change p.1 p.2,mean p.1 p.2)

variable {G : Exterior}

def total (U : Factor G) (B C : Flash G) := ∫ r in B.o..C.o, U.density r
def average (U : Factor G) (B C : Flash G) := total U B C/(C.o-B.o)

theorem computed {U : Factor G} (n : U.Dominant) (B C : Flash G) :
    total U B C = change (conclusion U B) (conclusion U C) := by
  have h : √G.h < min B.o C.o :=
    lt_min (B.inner.trans B.span) (C.inner.trans C.span)
  have d : ∀ r ∈ uIcc B.o C.o, HasDerivAt U.mass (U.density r) r :=
    fun r w => U.mass_change (h.trans_le w.1)
  exact integral_eq_sub_of_hasDerivAt d (intervalIntegrable_deriv_of_nonneg
    (HasDerivAt.continuousOn d) (fun r w => d r (mem_Icc_of_Ioo w))
    (fun r w => (n r (h.trans w.1)).1))

theorem answer {U : Factor G} (n : U.Dominant) (B C : Flash G) :
    pair (conclusion U B,conclusion U C) = (total U B C,average U B C) := by
  rw [average,computed n]
  rfl

theorem located {U : Factor G} (n : U.Dominant) {B C : Flash G} (e : B.o < C.o) :
    ∃ r ∈ Ioo B.o C.o, U.density r = average U B C := by
  have d : ∀ r ∈ Icc B.o C.o, HasDerivAt U.mass (U.density r) r :=
    fun _ w => U.mass_change ((B.inner.trans B.span).trans_le w.1)
  rw [average,computed n]
  exact exists_hasDerivAt_eq_slope U.mass U.density e
    (fun r w => (d r w).continuousAt.continuousWithinAt)
    (fun r w => d r (mem_Icc_of_Ioo w))

theorem pair_cont {a b : Result} (p : radius a < radius b) :
    ContinuousAt pair (a,b) := by
  have h : radius (a,b).2 - radius (a,b).1 ≠ 0 := (sub_pos.mpr p).ne'
  unfold pair mean change mass
  unfold radius at *
  fun_prop (disch := exact h)

theorem surround {U : Factor G} (n : U.Dominant) {B C : Flash G} (e : B.o < C.o)
    {W : Set (ℝ × ℝ)} (h : W ∈ 𝓝 (total U B C,average U B C)) :
    ∃ X ∈ 𝓝 (conclusion U B), ∃ Y ∈ 𝓝 (conclusion U C),
      ∀ a ∈ X, ∀ b ∈ Y, radius a < radius b ∧ pair (a,b) ∈ W := by
  have v : ∀ᶠ t : Result × Result in 𝓝 (conclusion U B,conclusion U C),
      radius t.1 < radius t.2 := by
    unfold radius
    exact (show Continuous (fun t : Result × Result => t.1.1.1) by fun_prop).continuousAt
      |>.eventually_lt (show Continuous (fun t : Result × Result => t.2.1.1) by
          fun_prop).continuousAt e
  have w := (pair_cont (a:=conclusion U B) (b:=conclusion U C) e).tendsto
  rw [answer n] at w
  obtain ⟨X,a,Y,b,k⟩ := mem_nhds_prod_iff.mp (inter_mem v (w h))
  exact ⟨X,a,Y,b,fun x s y t => @k (x,y) ⟨s,t⟩⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
