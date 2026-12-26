import math.BTZDevelopment

/-!
# Inverting the exterior developing map including the parabolic cases
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

/-- A coefficient in the two eigenframes. Signed arguments select
the two eigenlines, which coalesce at zero chiral rate. -/
def beam (k l : ℝ) (X : Mat) : ℝ :=
  X 0 0*l + X 0 1 + k*(X 1 0*l + X 1 1)

theorem boost (k t : ℝ) : cosh (k*t) + k * shear k t = exp (k*t) := by
  by_cases h : k = 0
  · simp [h]
  rw [shear,ite_eq_right h,mul_div_cancel₀ _ h,cosh_add_sinh]

theorem beam_left (k l t : ℝ) (X : Mat) :
    beam k l ((step (k^2) t).val * X) = exp (k*t) * beam k l X := by
  rw [hyperbolic,← boost]
  simp [block,beam,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem beam_right (k l t : ℝ) (X : Mat) :
    beam k l (X * (step (l^2) t).val) = beam k l X * exp (l*t) := by
  rw [hyperbolic,← boost]
  simp [block,beam,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def exteriorMap (k l t r x : ℝ) := develop (k^2) (l^2) t r x

theorem develop_val (a b t r x : ℝ) :
    (develop a b t r x).val = (step a (t+x)).val * (base r).val * (step b (t-x)).val := rfl

theorem read_beam (k l t r x : ℝ) :
    beam k l (exteriorMap k l t r x).val =
      exp (k*(t+x)) * (r+k+l) * exp (l*(t-x)) := by
  rw [exteriorMap,develop_val,beam_right,beam_left]
  simp [beam,base]
  ring

def weight (k l r : ℝ) (X : Mat) := log (beam k l X) - log (r+k+l)

theorem read_weight (k l t r x : ℝ) (h : 0 < r+k+l) :
    weight k l r (exteriorMap k l t r x).val = k*(t+x) + l*(t-x) := by
  rw [weight,read_beam,Real.log_mul (by positivity) (exp_pos _).ne',
    Real.log_mul (exp_pos _).ne' h.ne',Real.log_exp,Real.log_exp]
  ring

def uCoord (k l r : ℝ) (X : Mat) :=
  if k = 0 then (X 1 0*l + X 1 1)/beam k l X - 1/(r+l)
  else (weight k l r X - weight (-k) l r X)/(2*k)

def vCoord (k l r : ℝ) (X : Mat) :=
  if l = 0 then (X 0 0 + k*X 1 0)/beam k l X - 1/(r+k)
  else (weight k l r X - weight k (-l) r X)/(2*l)

theorem left_shear (l t r x : ℝ) :
    let X := (exteriorMap 0 l t r x).val
    X 1 0*l + X 1 1 = ((t+x)*(r+l)+1) * exp (l*(t-x)) := by
  simp only [exteriorMap,develop_val,zero_pow (by decide : 2 ≠ 0),parabolic,
    hyperbolic,← boost]
  simp [base, block,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem right_shear (k t r x : ℝ) :
    let X := (exteriorMap k 0 t r x).val
    X 0 0 + k*X 1 0 = ((t-x)*(r+k)+1) * exp (k*(t+x)) := by
  simp only [exteriorMap,develop_val,zero_pow (by decide : 2 ≠ 0),parabolic,
    hyperbolic,← boost]
  simp [base,block,Matrix.mul_apply,Fin.sum_univ_two]
  ring

variable {k l r : ℝ}

theorem read_u (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : k+l < r) (t x : ℝ) :
    uCoord k l r (exteriorMap k l t r x).val = t+x := by
  rw [uCoord]
  split
  · rename_i h
    subst k
    rw [left_shear,read_beam,zero_mul,exp_zero,one_mul,add_zero]
    have h : 0 < r+l := by linarith
    field_simp
    ring
  · have flip : exteriorMap k l t r x = exteriorMap (-k) l t r x := by
      simp [exteriorMap]
    rw [read_weight _ _ _ _ _ (by linarith),flip,read_weight _ _ _ _ _ (by linarith)]
    field_simp
    ring

theorem read_v (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : k+l < r) (t x : ℝ) :
    vCoord k l r (exteriorMap k l t r x).val = t-x := by
  rw [vCoord]
  split
  · rename_i h
    subst l
    rw [right_shear,read_beam,zero_mul,exp_zero,mul_one,add_zero]
    have h : 0 < r+k := by linarith
    field_simp
    ring
  · have flip : exteriorMap k l t r x = exteriorMap k (-l) t r x := by
      simp [exteriorMap]
    rw [read_weight _ _ _ _ _ (by linarith),flip,read_weight _ _ _ _ _ (by linarith)]
    field_simp
    ring

theorem exterior_injective (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : k+l < r)
    {t x v y s : ℝ} (hs : k+l < s) (e : exteriorMap k l t r x = exteriorMap k l v s y) :
    t = v ∧ r = s ∧ x = y := by
  have h := congrArg (angularSq (k^2) (l^2)) e
  simp only [exteriorMap,angular_norm] at h
  have he := (sq_eq_sq₀ (show 0 ≤ r by linarith) (show 0 ≤ s by linarith)).mp h
  subst s
  have hu := read_u hk hl hr t x
  have hv := read_v hk hl hr t x
  rw [e,read_u hk hl hr] at hu
  rw [e,read_v hk hl hr] at hv
  exact ⟨by linarith,rfl,by linarith⟩

/-- The three positive coefficients select one connected exterior. -/
def outer (k l : ℝ) (X : SL) := √(angularSq (k^2) (l^2) X)

def region (k l : ℝ) : Set SL :=
  {X | k+l < outer k l X ∧ 0 < beam k l X.val ∧
    0 < beam (-k) l X.val ∧ 0 < beam k (-l) X.val}

theorem inside (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : k+l < r) (t x : ℝ) :
    exteriorMap k l t r x ∈ region k l := by
  have hp (a b : ℝ) (h : 0 < r+a+b) : 0 < beam a b (exteriorMap a b t r x).val := by
    rw [read_beam]; positivity
  refine ⟨?_,hp k l (by linarith),?_,?_⟩
  · rwa [outer,exteriorMap,angular_norm,sqrt_sq (by linarith : 0 ≤ r)]
  · simpa only [exteriorMap,neg_sq] using hp (-k) l (by linarith)
  · simpa only [exteriorMap,neg_sq] using hp k (-l) (by linarith)

theorem product_beam (k l : ℝ) (X : SL) :
    beam (-k) l X.val * beam k (-l) X.val =
      angularSq (k^2) (l^2) X - (k-l)^2 := by
  have h : X.val 0 0*X.val 1 1-X.val 0 1*X.val 1 0 = 1 := (det_fin_two X.val).symm.trans X.property
  simp only [beam,angularSq,hill,Matrix.det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp
  linear_combination -((k-l)^2)*h

end
end Theory.BTZQuotient
