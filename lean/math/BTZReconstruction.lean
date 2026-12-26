import math.BTZExterior

/-!
# Exact image of the exterior developing map
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {k l r : ℝ} {X Y : SL}

/-- The determinant fixes the last missing entry, including when
the eigenframes cease to be bases. -/
theorem frame_unique (k l : ℝ) (hp : 0 < beam k l X.val)
    (hb : beam k l X.val = beam k l Y.val)
    (hu : X.val 1 0*l + X.val 1 1 = Y.val 1 0*l + Y.val 1 1)
    (hv : X.val 0 0 + k*X.val 1 0 = Y.val 0 0 + k*Y.val 1 0) : X = Y := by
  have det (Z : SL) :
      beam k l Z.val * Z.val 1 0 =
        (Z.val 0 0 + k*Z.val 1 0)*(Z.val 1 0*l + Z.val 1 1) - 1 := by
    unfold beam
    linear_combination -((det_fin_two Z.val).symm.trans Z.property)
  have h10 : X.val 1 0 = Y.val 1 0 := by
    apply mul_left_cancel₀ hp.ne'
    rw [det,hv,hu,hb,det]
  rw [h10] at hu hv
  have h00 := add_right_cancel hv
  have h11 := add_left_cancel hu
  rw [beam,beam,h00,h10,h11] at hb
  have h01 := add_left_cancel (add_right_cancel hb)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem weight_identity (hk : 0 ≤ k) (hl : 0 ≤ l) (h : X ∈ region k l) :
    weight (-k) l (outer k l X) X.val + weight k (-l) (outer k l X) X.val = 0 := by
  let r := outer k l X
  have hr : k+l < r := h.1
  have hrp : 0 < √(angularSq (k^2) (l^2) X) := (add_nonneg hk hl).trans_lt hr
  have hsq : r^2 = angularSq (k^2) (l^2) X := sq_sqrt (sqrt_pos.mp hrp).le
  have mul : beam (-k) l X.val * beam k (-l) X.val = (r+-k+l)*(r+k+-l) := by
    rw [product_beam,← hsq]; ring
  have z := congrArg log mul
  rw [log_mul h.2.2.1.ne' h.2.2.2.ne', log_mul (by linarith) (by linarith)] at z
  unfold weight
  dsimp only [r] at z
  linarith

theorem weight_formula (hk : 0 ≤ k) (hl : 0 ≤ l) (h : X ∈ region k l) :
    let r := outer k l X
    weight k l r X.val = k*uCoord k l r X.val + l*vCoord k l r X.val := by
  intro r
  have hu : 2*(k*uCoord k l r X.val) = weight k l r X.val - weight (-k) l r X.val := by
    by_cases e : k = 0
    · simp [e]
    rw [uCoord,ite_eq_right e]
    field_simp
  have hv : 2*(l*vCoord k l r X.val) = weight k l r X.val - weight k (-l) r X.val := by
    by_cases e : l = 0
    · simp [e]
    rw [vCoord,ite_eq_right e]
    field_simp
  have hz := weight_identity hk hl h
  dsimp only [r] at *
  linarith

theorem from_weight (hp : 0 < beam k l X.val) (hq : 0 < beam k l Y.val)
    (e : weight k l r X.val = weight k l r Y.val) : beam k l X.val = beam k l Y.val := by
  unfold weight at e
  simpa only [exp_log hp,exp_log hq] using congrArg exp (sub_left_inj.mp e)

theorem uniqueness (hk : 0 ≤ k) (hl : 0 ≤ l) (h : X ∈ region k l) (g : Y ∈ region k l)
    (er : outer k l X = outer k l Y)
    (eu : uCoord k l (outer k l X) X.val = uCoord k l (outer k l Y) Y.val)
    (ev : vCoord k l (outer k l X) X.val = vCoord k l (outer k l Y) Y.val) :
    X = Y := by
  have w := (weight_formula hk hl h)
  have z := (weight_formula hk hl g)
  dsimp only at w z
  rw [eu,ev,← z,er] at w
  rw [er] at eu ev
  have e := from_weight h.2.1 g.2.1 w
  refine frame_unique k l h.2.1 e ?_ ?_
  · by_cases a : k = 0
    · simp only [uCoord,ite_eq_left a,e,sub_left_inj] at eu
      exact (div_left_inj₀ g.2.1.ne').mp eu
    · simp only [uCoord,ite_eq_right a,w,div_left_inj₀ (show 2*k ≠ 0 by positivity),
        sub_right_inj] at eu
      have d := from_weight h.2.2.1 g.2.2.1 eu
      apply mul_left_cancel₀ a
      unfold beam at e d
      linarith
  · by_cases a : l = 0
    · simp only [vCoord,ite_eq_left a,e,sub_left_inj] at ev
      exact (div_left_inj₀ g.2.1.ne').mp ev
    · simp only [vCoord,ite_eq_right a,w,div_left_inj₀ (show 2*l ≠ 0 by positivity),
        sub_right_inj] at ev
      have d := from_weight h.2.2.2 g.2.2.2 ev
      apply mul_left_cancel₀ a
      unfold beam at e d
      linarith

abbrev Coordinates := ℝ × ℝ × ℝ
def outside (k l : ℝ) : Set Coordinates := {p | k+l < p.2.2}

def imagePoint (k l : ℝ) (p : Coordinates) := exteriorMap k l p.2.1 p.2.2 p.1

def inversePoint (k l : ℝ) (X : SL) : Coordinates :=
  let r := outer k l X
  let u := uCoord k l r X.val
  let v := vCoord k l r X.val
  ((u-v)/2,(u+v)/2,r)

theorem inverse_image (hk : 0 ≤ k) (hl : 0 ≤ l) {p : Coordinates} (hp : p ∈ outside k l) :
    inversePoint k l (imagePoint k l p) = p := by
  obtain ⟨x,t,y⟩ := p
  change k+l < y at hp
  have h : outer k l (exteriorMap k l t y x) = y := by
    rw [outer,exteriorMap,angular_norm,sqrt_sq (by linarith : 0 ≤ y)]
  simp only [imagePoint,inversePoint,h,read_u hk hl hp,read_v hk hl hp,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem image_inverse (hk : 0 ≤ k) (hl : 0 ≤ l) (h : X ∈ region k l) :
    imagePoint k l (inversePoint k l X) = X := by
  let r := outer k l X
  let u := uCoord k l r X.val
  let v := vCoord k l r X.val
  let Y := exteriorMap k l ((u+v)/2) r ((u-v)/2)
  have hr : k+l < r := h.1
  have e : outer k l Y = r := by
    unfold Y
    rw [outer,exteriorMap,angular_norm,sqrt_sq (by linarith : 0 ≤ r)]
  apply uniqueness hk hl (inside hk hl hr ((u+v)/2) ((u-v)/2)) h e
  · change uCoord k l (outer k l Y) Y.val = u
    rw [e]
    unfold Y
    rw [read_u hk hl hr]
    ring
  · change vCoord k l (outer k l Y) Y.val = v
    rw [e]
    unfold Y
    rw [read_v hk hl hr]
    ring

theorem image_exact (hk : 0 ≤ k) (hl : 0 ≤ l) :
    imagePoint k l '' outside k l = region k l := by
  ext X
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact inside hk hl hp _ _
  · intro h
    exact ⟨inversePoint k l X,h.1,image_inverse hk hl h⟩

end
end Theory.BTZQuotient
