import math.EventSphericalReading

/-!
# An exterior with an unknown strictly concave profile

The independent variable x in the forward problem is squared areal
radius. F(x) is the lapse, A and J are its two derivatives. The
reconstruction will not be supplied with any of these functions or
with the assignment of radii to observations.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real

structure Exterior where
  h : ℝ
  p : ℝ
  F : ℝ → ℝ
  A : ℝ → ℝ
  J : ℝ → ℝ
  hh : 0 < h
  hp : h < p
  horizon : F h = 0
  photon : F p = p*A p
  first : ∀ x ≥ h, HasDerivAt F (A x) x
  second : ∀ x ≥ h, HasDerivAt A (J x) x
  rising : ∀ x ≥ h, 0 < A x
  falling : ∀ x ≥ h, J x < 0
  bounded : ∀ x ≥ h, F x ≤ 1

namespace Exterior
variable (G : Exterior) {x y : ℝ}

def Q (x : ℝ) := G.F x - x*G.A x
def line (x y : ℝ) := G.Q x + y*G.A x

theorem p_pos : 0 < G.p := G.hh.trans G.hp

theorem anti : StrictAntiOn G.A (Ici G.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x h => (G.second x h).continuousAt.continuousWithinAt
  · intro x h
    have a := interior_subset h
    rw [(G.second x a).deriv]
    exact G.falling _ a

theorem contact (x : ℝ) : G.line x x = G.F x := by simp [line,Q]

theorem strict_support (a : G.h ≤ x) (b : x < y) :
    G.F y < G.line x y ∧ G.F x < G.line y x := by
  have c : ContinuousOn G.F (Icc x y) :=
    fun z hz => (G.first z (a.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope G.F G.A b c
    (fun v hv => G.first v (a.trans hv.1.le))
  have d : G.h ≤ z := a.trans hz.1.le
  have f := G.anti a d hz.1
  have g := G.anti d (a.trans b.le) hz.2
  rw [e,div_lt_iff₀ (sub_pos.mpr b)] at f
  rw [e,lt_div_iff₀ (sub_pos.mpr b)] at g
  unfold line Q
  constructor <;> linarith

theorem support (a : G.h ≤ x) (b : G.h ≤ y) : G.F y ≤ G.line x y := by
  rcases lt_trichotomy x y with k|rfl|k
  · exact (G.strict_support a k).1.le
  · exact (G.contact _).ge
  · exact (G.strict_support b k).2.le

theorem intercept_pos (a : G.p < x) : 0 < G.Q x := by
  have b := (G.strict_support G.hp.le a).2
  have c := G.anti G.hp.le (G.hp.le.trans a.le) a
  rw [line,G.photon] at b
  linarith [mul_lt_mul_of_pos_left c G.p_pos]

theorem intercept_lt (a : G.p < x) : G.Q x < 1 := by
  have d := (G.hp.trans a).le
  exact lt_of_lt_of_le (sub_lt_self _ (mul_pos (G.p_pos.trans a) (G.rising x d))) (G.bounded x d)

/-- The maximum of F(x)/x on the whole exterior is A(p). -/
theorem optical_maximum (a : G.h ≤ x) :
    G.F x / x ≤ G.A G.p ∧ (G.F x / x = G.A G.p ↔ x = G.p) := by
  have u := G.hh.trans_le a
  have l : G.line G.p x = x*G.A G.p := by rw [line,Q,G.photon,sub_self,zero_add]
  rcases lt_trichotomy G.p x with k|rfl|k
  · have e := (G.strict_support G.hp.le k).1
    rw [l,mul_comm] at e
    have b := (div_lt_iff₀ u).mpr e
    exact ⟨b.le,iff_of_false b.ne k.ne'⟩
  · rw [G.photon,mul_div_cancel_left₀ _ u.ne']
    simp
  · have e := (G.strict_support a k).2
    rw [l,mul_comm] at e
    have b := (div_lt_iff₀ u).mpr e
    exact ⟨b.le,iff_of_false b.ne k.ne⟩

def site (x : ℝ) (a : G.p < x) : Site where
  r := √x
  f := G.F x
  a := G.A x
  l := G.A x + 2*x*G.J x
  hr := sqrt_pos.mpr (G.p_pos.trans a)
  ha := G.rising _ (G.hp.trans a).le
  hq := by rw [sq_sqrt (G.p_pos.trans a).le]; exact G.intercept_pos a
  hsmall := by rw [sq_sqrt (G.p_pos.trans a).le]; exact G.intercept_lt a
  bending := add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) (G.p_pos.trans a)) (G.falling _ (G.hp.trans a).le))

theorem site_q (a : G.p < x) : (G.site x a).q = G.Q x := by
  simp [Site.q,site,Q,sq_sqrt (G.p_pos.trans a).le]

end Exterior
end
end Theory.EventGeometry.Spherical
