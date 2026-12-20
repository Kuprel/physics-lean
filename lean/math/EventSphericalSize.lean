import math.EventSphericalSource
import math.EventSphericalProfile

/-!
# Bounding the inner area and testing saturation

D and T are the density and angular pressure coefficients of the
Einstein tensor after multiplication by squared radius. The mass
expression below is four times the squared spherical mass. The
derivatives make explicit which source inequalities are needed.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real

def areaLimit (a q : ℝ) := 4 * (1-q)^3 / (27*a)

namespace Exterior
variable (G : Exterior) {x y : ℝ}

def D (x : ℝ) := densityTerm x (G.F x) (G.A x)
def T (x : ℝ) := pressureTerm x (G.A x) (G.J x)
def massSq (x : ℝ) := x*(1-G.F x)^2
def area := 4*π*G.h
def Nonnegative := ∀ x ≥ G.h, 0 ≤ G.D x
def Weak := G.Nonnegative ∧ ∀ x ≥ G.h, 0 ≤ G.D x + G.T x
def Dominant := G.Weak ∧ ∀ x ≥ G.h, G.T x ≤ G.D x

theorem mass_change (h : G.h ≤ x) :
    HasDerivAt G.massSq ((1-G.F x)*G.D x) x := by
  apply ((hasDerivAt_id' x).mul (((G.first x h).const_sub 1).pow 2)).congr_deriv
  simp only [Pi.pow_apply,D,densityTerm]
  ring

theorem weighted_change (h : G.h ≤ x) :
    HasDerivAt (fun t => t * G.D t) (G.D x - G.T x) x := by
  have d := ((G.first x h).const_sub 1).sub
    (((hasDerivAt_id' x).const_mul 2).mul (G.second x h))
  apply ((hasDerivAt_id' x).mul d).congr_deriv
  simp only [D,densityTerm,T,pressureTerm,Pi.sub_apply,Pi.mul_apply]
  ring

theorem at_horizon : G.massSq G.h = G.h := by simp [massSq,G.horizon]

theorem mass_monotone (n : G.Nonnegative) : MonotoneOn G.massSq (Ici G.h) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x h => (G.mass_change h).continuousAt.continuousWithinAt
  · exact fun x h => (G.mass_change (interior_subset h)).differentiableAt.differentiableWithinAt
  intro x h
  have e : G.h ≤ x := interior_subset h
  rw [(G.mass_change e).deriv]
  exact mul_nonneg (sub_nonneg.mpr (G.bounded _ e)) (n x e)

theorem weighted_monotone (n : G.Dominant) :
    MonotoneOn (fun t => t*G.D t) (Ici G.h) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x h => (G.weighted_change h).continuousAt.continuousWithinAt
  · exact fun x h => (G.weighted_change (interior_subset h)).differentiableAt.differentiableWithinAt
  intro x h
  have e : G.h ≤ x := interior_subset h
  rw [(G.weighted_change e).deriv]
  exact sub_nonneg.mpr (n.2 _ e)

theorem zero_inside (n : G.Dominant) (k : G.D x = 0) (a : G.h ≤ y) (b : y ≤ x) :
    G.D y = 0 := by
  have e : y*G.D y ≤ x*G.D x := G.weighted_monotone n a (a.trans b) b
  rw [k,mul_zero] at e
  exact le_antisymm (nonpos_of_mul_nonpos_right e (G.hh.trans_le a)) (n.1.1 y a)

theorem recover_horizon (n : G.Dominant) (a : G.h < x) (k : G.D x = 0) :
    G.h = G.massSq x := by
  let d : ℝ → ℝ := fun y => (1-G.F y)*G.D y
  have w : ContinuousOn G.massSq (Icc G.h x) :=
    fun _ b => (G.mass_change b.1).continuousAt.continuousWithinAt
  obtain ⟨y,b,c⟩ := exists_hasDerivAt_eq_slope G.massSq d a w
    (fun _ q => G.mass_change q.1.le)
  have v : d y = 0 := by simp [d,G.zero_inside n k b.1.le b.2.le]
  rw [v,G.at_horizon,eq_div_iff (sub_pos.mpr a).ne',zero_mul] at c
  exact (sub_eq_zero.mp c.symm).symm

theorem gap_identity (a : G.h ≤ x) :
    (areaLimit (G.A x) (G.Q x) - G.massSq x) * (27*G.A x) =
      (G.D x)^2 * (G.D x + 3*(1-G.Q x)) := by
  have k := G.rising _ a
  rw [areaLimit,sub_mul,div_mul_cancel₀ _ (by positivity),D,densityTerm,Q,massSq]
  ring

theorem bound (n : G.Nonnegative) (a : G.p < x) :
    G.h ≤ areaLimit (G.A x) (G.Q x) := by
  have u := (G.hp.trans a).le
  have e := G.mass_monotone n (show G.h ∈ Ici G.h by simp) u u
  rw [G.at_horizon] at e
  apply e.trans
  have p := G.rising x u
  have q := G.intercept_lt a
  have w := n x u
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < 27*G.A x by positivity)
  rw [G.gap_identity u]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem saturates (n : G.Dominant) (a : G.p < x) :
    G.h = areaLimit (G.A x) (G.Q x) ↔ G.D x = 0 := by
  have u := G.hp.trans a
  have k := G.rising x u.le
  have b := G.gap_identity u.le
  constructor
  · intro e
    have y := G.mass_monotone n.1.1 (show G.h ∈ Ici G.h by simp) u.le u.le
    rw [G.at_horizon, e] at y
    by_contra m
    have q := G.intercept_lt a
    have v := n.1.1 x u.le
    have p := mul_pos (sq_pos_of_ne_zero m) (show 0 < G.D x + 3*(1-G.Q x) by linarith)
    linarith only [b,p,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr y)
      (show 0 ≤ 27*G.A x by positivity)]
  · intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at b
    rw [G.recover_horizon n u e]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right (by positivity))).symm

end Exterior
end
end Theory.EventGeometry.Spherical
