import math.EventAreaFloor

/-!
# A two-clock test with no optical calibration

The effective area at the photon sphere is fixed by the peak.
It lies between the true inner area and the estimate at any
outer clock. Equality of two distinct clock estimates under the
dominant energy inequalities fixes the entire radial profile
from the inner zero to the farther clock, and predicts both caps.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital

namespace Exterior
variable (G : Exterior) {x y : ℝ}

theorem density_identity (x : ℝ) : G.D x = 1-G.Q x-3*x*G.A x := by
  rw [D,densityTerm,Q]; ring

theorem peak_size : G.upper G.p = 4/(27*G.A G.p) := by
  simp [upper,areaLimit,Q,G.photon]

theorem peak_bounds (n : G.Nonnegative) (a : G.p < x) :
    G.h ≤ 4/(27*G.A G.p) ∧ 4/(27*G.A G.p) ≤ G.upper x := by
  rw [← G.peak_size]
  have e := G.mass_monotone n (show G.h ∈ Ici G.h by simp) G.hp.le G.hp.le
  rw [G.at_horizon] at e
  constructor
  · exact e.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by
        rw [upper,G.gap_identity G.hp.le]
        have q : G.Q G.p = 0 := by rw [Q,G.photon,sub_self]
        exact mul_nonneg (sq_nonneg _) (by linarith [n _ G.hp.le]))
      (show 0 < 27*G.A G.p from mul_pos (by norm_num) (G.rising _ G.hp.le))))
  obtain ⟨u,b,k⟩ := exists_hasDerivAt_eq_slope G.upper
    (fun z => G.weight z * G.D z) a
    (fun _ h => (G.upper_deriv (G.hp.le.trans h.1)).continuousAt.continuousWithinAt)
    (fun _ h => G.upper_deriv (G.hp.le.trans h.1.le))
  have v := mul_nonneg (G.weight_pos b.1).le (n u (G.hp.trans b.1).le)
  rw [k,le_div_iff₀ (sub_pos.mpr a),zero_mul] at v
  exact sub_nonneg.mp v

theorem inner_vacuum (n : G.Dominant) (h : G.D x = 0) (u : G.h ≤ y) (w : y ≤ x) :
    G.F y = 1-√(G.h/y) := by
  have p := G.hh.trans_le u
  have e : G.h = G.massSq y := by
    rcases u.eq_or_lt with rfl|b
    · exact G.at_horizon.symm
    · exact G.recover_horizon n b (G.zero_inside n h u w)
  have q : G.h/y = (1-G.F y)^2 := by
    rw [e,massSq,mul_div_cancel_left₀ _ p.ne']
  rw [q,sqrt_sq (sub_nonneg.mpr (G.bounded _ u)),sub_sub_cancel]

theorem at_saturation (n : G.Dominant) (a : G.p < x) (e : G.h = G.upper x) :
    G.D x = 0 ∧ G.p = 9*G.h/4 ∧ G.A G.p = 4/(27*G.h) := by
  have d := (G.saturates n a).mp e
  have b := G.peak_bounds n.1.1 a
  have l := G.rising _ G.hp.le
  have k : G.h = 4/(27*G.A G.p) := le_antisymm b.1 (b.2.trans e.ge)
  have u := (eq_div_iff (by positivity : 27*G.A G.p ≠ 0)).mp k
  have w := G.zero_inside n d G.hp.le a.le
  rw [D,densityTerm,G.photon] at w
  have h := G.hh
  refine ⟨d,?_,?_⟩
  · apply mul_right_cancel₀ l.ne'
    linarith only [u,w]
  · rw [eq_div_iff (by positivity)]
    linarith only [u]

end Exterior

private theorem shadow_algebra {q a : ℝ} (p : 0 < q) (h : q < 1) (k : 0 < a) :
    q / (((1-q)/(3*a)) * (4/(27*areaLimit a q) - a)) = orbiting q := by
  have z : 0 < 1-q := sub_pos.mpr h
  have g : 0 < 3-3*q+q^2 := by nlinarith
  have v : 0 < areaLimit a q := by unfold areaLimit; positivity
  have t : 0 < 4/(27*areaLimit a q)-a := by
    rw [sub_pos,lt_div_iff₀ (by positivity),areaLimit]
    have r := pow_lt_one₀ z.le (show 1-q < 1 by linarith) (by decide : 3 ≠ 0)
    field_simp
    linarith
  rw [orbiting,div_eq_div_iff (by positivity) g.ne',areaLimit]
  field_simp
  ring

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

theorem cap_at_equality (n : G.Dominant) (k : G.h = size (P i)) :
    f.x i = (1-intercept (P i))/(3*slope (P i)) ∧
    f.signal i = orbiting (intercept (P i)) := by
  have d := G.at_saturation n (f.outer i) (k.trans (f.size_eq i))
  have p : 0 < slope (P i) := by rw [f.slope_eq]; exact G.rising _ (f.inside _)
  have q : 0 < intercept (P i) := by rw [f.intercept_eq]; exact G.intercept_pos (f.outer i)
  have h : intercept (P i) < 1 := by rw [f.intercept_eq]; exact G.intercept_lt (f.outer i)
  have m : f.x i = (1-intercept (P i))/(3*slope (P i)) := by
    rw [eq_div_iff (by positivity),f.intercept_eq,f.slope_eq]
    linarith only [d.1,G.density_identity (f.x i)]
  refine ⟨m,?_⟩
  rw [signal,angular,m,d.2.2,k]
  exact shadow_algebra q h p

theorem two_skies (n : G.Dominant) (b : slope (P j) < slope (P i))
    (e : estimate (P i) = estimate (P j)) :
    G.area = estimate (P i) ∧ G.p = 9*G.h/4 ∧
    (∀ y ∈ Icc G.h (f.x j), G.F y = 1-√(G.h/y)) ∧
    Cap (f.sees i) (orbiting (intercept (P i))) ∧
    Cap (f.sees j) (orbiting (intercept (P j))) := by
  have l := (f.area_rigidity n b e).1
  have g : G.h = size (P i) := mul_left_cancel₀ (by positivity : 4*π ≠ 0) l
  have h : G.h = size (P j) := mul_left_cancel₀ (by positivity : 4*π ≠ 0) (l.trans e)
  have w := G.at_saturation n (f.outer j) (h.trans (f.size_eq j))
  exact ⟨l,w.2.1,fun _ v => G.inner_vacuum n w.1 v.1 v.2,
    by rw [← (f.cap_at_equality n g).2]; exact f.observed i,
    by rw [← (f.cap_at_equality n h).2]; exact f.observed j⟩

end Fits
end
end Theory.EventGeometry.Spherical
