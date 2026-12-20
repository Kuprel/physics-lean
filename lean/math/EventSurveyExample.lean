import math.EventSixOrbits

/-!
# A conditional angular prediction from six tables and one angular reading

The six hypotheses are pairs of recovered numbers. No location, mass,
vacuum law or common elapsed time is part of the inference.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

theorem Exterior.radial_derivatives (G : Exterior) {r : ℝ} (h : G.h ≤ r^2) :
    HasDerivAt (fun u => G.F (u^2)) (2*(r*G.A (r^2))) r ∧
    HasDerivAt (fun u => u*G.A (u^2)) (G.A (r^2) + 2*r^2*G.J (r^2)) r := by
  have d := (hasDerivAt_id' r).pow 2
  constructor
  · apply ((G.first _ h).comp (h := fun u : ℝ => u^2) r d).congr_deriv
    ring
  · apply ((hasDerivAt_id' r).mul ((G.second _ h).comp (h := fun u : ℝ => u^2) r d)).congr_deriv
    simp only [Function.comp_apply]
    ring

def Pair (p : Snapshot) (a q : ℝ) : Prop := slope p = a ∧ intercept p = q

theorem Fits.forecast {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
    {u i v w j z : E}
    (hu : Pair (P u) (1000/205379) (29/59))
    (hi : Pair (P i) (1/216) (1/2))
    (hv : Pair (P v) (1000/226981) (31/61))
    (hw : Pair (P w) (1000/1685159) (89/119))
    (hj : Pair (P j) (1/1728) (3/4))
    (hz : Pair (P z) (1000/1771561) (91/121))
    (h : f.signal i = 3/7) :
    194960367/1396912451 < f.signal j ∧ f.signal j < 1434702249/9814663397 := by
  have l := f.six (u:=u) (i:=i) (v:=v) (w:=w) (j:=j) (z:=z)
    (by rw [hi.1,hu.1]; norm_num) (by rw [hv.1,hi.1]; norm_num)
    (by rw [hj.1,hw.1]; norm_num) (by rw [hz.1,hj.1]; norm_num)
    (by rw [hj.1,hi.1]; norm_num)
  rw [h,lowerLight,upperLight,ceiling,floorPeak] at l
  simp only [crossing,hu.1,hu.2,hi.1,hi.2,hv.1,hv.2,hw.1,hw.2,hj.1,hj.2,hz.1,hz.2] at l
  norm_num at l ⊢
  exact l

/-- A witness for all six inputs and an independent value for the target. -/
theorem realized :
    ∃ (E : Type) (P : E → Snapshot) (f : Fits P vacuum) (u i v w j z : E),
    Pair (P u) (1000/205379) (29/59) ∧ Pair (P i) (1/216) (1/2) ∧
    Pair (P v) (1000/226981) (31/61) ∧ Pair (P w) (1000/1685159) (89/119) ∧
    Pair (P j) (1/1728) (3/4) ∧ Pair (P z) (1000/1771561) (91/121) ∧
    f.signal i = 3/7 ∧ f.signal j = 1/7 := by
  obtain ⟨P,f,_,loc,_⟩ := vacuum.survey
  let k (r : ℝ) (hr : 3 < r) : Set.Ioi vacuum.p :=
    ⟨r^2,show (9:ℝ) < r^2 by nlinarith⟩
  have pair (r : ℝ) (hr : 3 < r) : Pair (P (k r hr)) (1/r^3) (1-3/r) := by
    have e : 0 < r := by linarith
    rw [Pair,f.slope_eq,f.intercept_eq,loc]
    change 1 / (r^2 * √(r^2)) = 1/r^3 ∧
      1 - 2 / √(r^2) - r^2 * (1 / (r^2 * √(r^2))) = 1-3/r
    rw [sqrt_sq e.le]
    constructor <;> field_simp
    ring
  refine ⟨_,P,f,k (59/10) (by norm_num),k 6 (by norm_num),k (61/10) (by norm_num),
    k (119/10) (by norm_num),k 12 (by norm_num),k (121/10) (by norm_num),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert pair (59/10) (by norm_num) using 1 <;> norm_num
  · convert pair 6 (by norm_num) using 1 <;> norm_num
  · convert pair (61/10) (by norm_num) using 1 <;> norm_num
  · convert pair (119/10) (by norm_num) using 1 <;> norm_num
  · convert pair 12 (by norm_num) using 1 <;> norm_num
  · convert pair (121/10) (by norm_num) using 1 <;> norm_num
  · rw [Fits.signal,angular,f.intercept_eq,f.slope_eq,loc]
    norm_num [k,Exterior.Q,vacuum]
  · rw [Fits.signal,angular,f.intercept_eq,f.slope_eq,loc]
    norm_num [k,Exterior.Q,vacuum]

end
end Theory.EventGeometry.Spherical
