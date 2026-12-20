import math.EventNinetySix

/-!
# A shell crossing the ambiguous location in the example

The two endpoint radii are 16 and 24. A common flash at 6
makes the long runs eligible everywhere from 16 outward.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology

def station (r : ℝ) (h : 16 ≤ r) : Flash Halo.model :=
  ⟨6,r,by norm_num [Halo.model],by norm_num [Halo.model],by norm_num [Halo.model]; linarith⟩

theorem share_ok {F : Flash Halo.model} (q : 6 ≤ F.s) (v : 16 ≤ F.o) :
    share Halo.factor F.s F.o < 1 := by
  have u := radial_pos (F.inner.trans F.span)
  have b : missing Halo.factor F < 1/2 := by
    apply (Sparse.Example.cost F q).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_gt_three,one_div_pos.mpr u]
  have m : 4 < spinRatio F^2 := by
    rw [spinRatio,Flash.ω,div_pow,
      sq_sqrt (Halo.model.rising _ Halo.model.hp.le).le,
      sq_sqrt (Halo.model.rising _ (Halo.model.hp.trans F.above).le).le,
      Halo.parameters.2.2.2.2.1]
    change 4 < _ / Halo.a (√(F.o^2))
    rw [sqrt_sq u.le,Halo.a]
    field_simp
    have d : 2*16*(16+4)^2 ≤ 2*F.o*(F.o+4)^2 := by gcongr
    linarith
  have z : 2 < spinRatio F := by nlinarith only [m,faster F]
  rw [share_eq]
  linarith only [b,one_div_lt_one_div_of_lt (by norm_num) z]

def inner := station 16 le_rfl
def outer := station 24 (by norm_num)
def shell : ℝ × ℝ := (3497/6720,3497/53760)

theorem shell_value :
    (total Halo.factor inner outer,average Halo.factor inner outer) = shell := by
  rw [← answer Halo.dominant]
  norm_num [shell,pair,mean,change,mass,radius,conclusion,Sparse.result,
    Flash.x,inner,outer,station,Halo.factor,Halo.d,Halo.e,Halo.model,Halo.f]

theorem observe {W : Set (ℝ × ℝ)} (h : W ∈ 𝓝 shell) :
    ∀ᶠ j in atTop, ∃ (z : Reports) (ε : ℝ), Ends Halo.factor inner outer j z ∧ 0 < ε ∧
      ∀ y : Reports, max (dist y.1 z.1) (dist y.2 z.2) < ε → Forces W j y := by
  rw [← shell_value] at h
  exact ninety_six Halo.dominant
    (available Halo.dominant (share_ok (F:=inner) le_rfl le_rfl))
    (available Halo.dominant (share_ok (F:=outer) le_rfl (by norm_num [outer,station])))
    (by norm_num [inner,outer,station]) h

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
