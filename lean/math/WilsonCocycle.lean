import math.WilsonMidPair
import math.WilsonFollow
import math.WilsonBend

/-!
# Comparison of two fields through a third one

The averaged maps `ties` between two fields u and v differ from the product of the maps between u and
w and between w and v by at most `blur w u + blur w v` (`cocycle`). The blur is built from the squares
of the distances between the lines of w in the frames of u and the lines of u on the lower levels. So
the distance between the lines of u and v is at most `cost w u + cost w v` (`mismatch_le`).
-/

set_option autoImplicit false

namespace Theory.WilsonCocycle
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonMidPair
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m : ℕ)

/-- The mean of the squares of the distances between the paths in a block. -/
def gust (w u : Cell → Uni N) (j : ℕ) (y : Axis → ℤ) : ℝ :=
  𝔼 b ∈ brick A m, ‖((way (follow A m w u j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
    ((way (knits A m j u) (wide m • y) b : Uni N) : Matrix N N ℂ)‖^2

/-- The error of the product of two averaged maps. -/
def blur (w u : Cell → Uni N) : ℕ → (Axis → ℤ) → ℝ
  | 0,_ => 0
  | j+1,y => 2 * blur w u j (wide m • y) + 𝔼 b ∈ brick A m, blur w u j (wide m • y + b) +
      13 * gust A m w u j y

variable {A m} {u v w : Cell → Uni N}

theorem gust_nonneg (j : ℕ) (y : Axis → ℤ) : 0 ≤ gust A m w u j y :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem blur_nonneg (j : ℕ) (y : Axis → ℤ) : 0 ≤ blur A m w u j y := by
  induction j generalizing y with
  | zero => exact le_rfl
  | succ j ih =>
    exact add_nonneg (add_nonneg (mul_nonneg two_pos.le (ih _)) (expect_nonneg fun _ _ => ih _))
      (mul_nonneg (by norm_num) (gust_nonneg j y))

/-- The lines of w in the frames of u, written with the maps from u to w. -/
theorem follow_ties (j : ℕ) : follow A m w u j =
    regauge (ties A m u w (fun _ => 1) j) (knits A m j w) := by
  have t : ties A m w u (fun _ => 1) j = fun y => (ties A m u w (fun _ => 1) j y)⁻¹ := by
    funext y
    rw [← ties_inv]
    simp only [inv_one]
  rw [knits_follow A m w u j,t]
  funext e
  simp only [regauge_apply]
  group

/-- The lines of w in the frames of v, written with the maps from w to v. -/
theorem follow_ties' (j : ℕ) : follow A m w v j =
    regauge (fun y => (ties A m w v (fun _ => 1) j y)⁻¹) (knits A m j w) := by
  rw [knits_follow A m w v j]
  funext e
  simp only [regauge_apply]
  group

omit [Extra] in
theorem dist_mul (a b x y : Uni N) : ‖((a * x * b : Uni N) : Matrix N N ℂ) - (a * y * b : Uni N)‖ =
    ‖(x : Matrix N N ℂ) - (y : Matrix N N ℂ)‖ := by
  rw [WilsonBend.dist_mul_right,WilsonBend.dist_mul_left]

/-- **The averaged maps are almost multiplicative.** -/
theorem cocycle (j : ℕ) (y : Axis → ℤ) : ‖(ties A m u v (fun _ => 1) j y : Matrix N N ℂ) -
    (ties A m u w (fun _ => 1) j y * ties A m w v (fun _ => 1) j y : Uni N)‖ ≤
      blur A m w u j y + blur A m w v j y := by
  induction j generalizing y with
  | zero => simp [ties,blur]
  | succ j ih =>
    let o : (Axis → ℤ) → Uni N := fun _ => 1
    let r := rung m (knits A m j u) (knits A m j v) (ties A m u v o j) y
    let p := rung m (knits A m j u) (knits A m j w) (ties A m u w o j) y
    let q := rung m (knits A m j w) (knits A m j v) (ties A m w v o j) y
    have hs : (brick A m).Nonempty := ⟨0,zero_brick⟩
    have rp (b : Axis → ℤ) : ‖(r b : Matrix N N ℂ) - (p b * q b : Uni N)‖ ≤
        blur A m w u j (wide m • y + b) + blur A m w v j (wide m • y + b) := by
      have e : p b * q b = way (knits A m j u) (wide m • y) b *
          (ties A m u w o j (wide m • y + b) * ties A m w v o j (wide m • y + b)) *
            (way (knits A m j v) (wide m • y) b)⁻¹ := by
        simp only [p,q,rung]
        group
      rw [e]
      exact (dist_mul _ _ _ _).trans_le (ih _)
    have p0 (b : Axis → ℤ) : ‖(p b : Matrix N N ℂ) - (p 0 : Matrix N N ℂ)‖ =
        ‖((way (follow A m w u j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
          ((way (knits A m j u) (wide m • y) b : Uni N) : Matrix N N ℂ)‖ := by
      rw [follow_ties,way_regauge,norm_sub_rev (_ : Matrix N N ℂ) (way (knits A m j u) _ b : Uni N)]
      have h := dist_mul 1 (ties A m u w o j (wide m • y + b) * (way (knits A m j w) (wide m • y) b)⁻¹)
        (way (knits A m j u) (wide m • y) b) (ties A m u w o j (wide m • y) *
          way (knits A m j w) (wide m • y) b * (ties A m u w o j (wide m • y + b))⁻¹)
      rw [← h]
      congr 3
      · simp only [p,rung]
        group
      · simp only [p,rung,way_zero,add_zero]
        group
    have q0 (b : Axis → ℤ) : ‖(q b : Matrix N N ℂ) - (q 0 : Matrix N N ℂ)‖ =
        ‖((way (follow A m w v j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
          ((way (knits A m j v) (wide m • y) b : Uni N) : Matrix N N ℂ)‖ := by
      rw [follow_ties',way_regauge]
      have h := dist_mul (ties A m w v o j (wide m • y)) (way (knits A m j v) (wide m • y) b)⁻¹
        ((ties A m w v o j (wide m • y))⁻¹ * way (knits A m j w) (wide m • y) b *
          ((ties A m w v o j (wide m • y + b))⁻¹)⁻¹) (way (knits A m j v) (wide m • y) b)
      rw [← h]
      congr 3
      · simp only [q,rung]
        group
      · simp only [q,rung,way_zero,add_zero]
        group
    have a1 := mid_lip (s := brick A m) (o := 0) (u := r) (v := fun b => p b * q b) hs
    have a2 := mid_pair (s := brick A m) (o := 0) (p := p) (q := q) hs
    simp only [p0,q0] at a2
    have a3 := expect_le_expect (s := brick A m) fun b _ => rp b
    rw [expect_add_distrib] at a3
    have a4 := rp 0
    rw [add_zero] at a4
    have t := norm_sub_le_norm_sub_add_norm_sub ((mid (brick A m) 0 r : Uni N) : Matrix N N ℂ)
      ((mid (brick A m) 0 fun b => p b * q b : Uni N) : Matrix N N ℂ)
      ((mid (brick A m) 0 p * mid (brick A m) 0 q : Uni N) : Matrix N N ℂ)
    change ‖((mid (brick A m) 0 r : Uni N) : Matrix N N ℂ) -
      ((mid (brick A m) 0 p * mid (brick A m) 0 q : Uni N) : Matrix N N ℂ)‖ ≤
        2 * blur A m w u j (wide m • y) + 𝔼 b ∈ brick A m, blur A m w u j (wide m • y + b) +
          13 * gust A m w u j y + (2 * blur A m w v j (wide m • y) +
            𝔼 b ∈ brick A m, blur A m w v j (wide m • y + b) + 13 * gust A m w v j y)
    unfold gust
    linarith only [t,a1,a2,a3,a4]

/-! ## The distance of the lines -/

variable (A m)

/-- The distance between the lines of u and v of level J from 0 in the direction c. -/
def mismatch (J : ℕ) (c : Axis) (u v : Cell → Uni N) : ℝ :=
  ‖(knits A m J u (0,c) : Matrix N N ℂ) - (ties A m u v (fun _ => 1) J 0 * knits A m J v (0,c) *
    (ties A m u v (fun _ => 1) J (unit c))⁻¹ : Uni N)‖

/-- The cost of the comparison of u with w. -/
def cost (J : ℕ) (c : Axis) (w u : Cell → Uni N) : ℝ :=
  ‖(follow A m w u J (0,c) : Matrix N N ℂ) - (knits A m J u (0,c) : Matrix N N ℂ)‖ +
    blur A m w u J 0 + blur A m w u J (unit c)

variable {A m} {J : ℕ} {c : Axis}

theorem cost_nonneg : 0 ≤ cost A m J c w u :=
  add_nonneg (add_nonneg (norm_nonneg _) (blur_nonneg _ _)) (blur_nonneg _ _)

theorem mismatch_le : mismatch A m J c u v ≤ cost A m J c w u + cost A m J c w v := by
  let o : (Axis → ℤ) → Uni N := fun _ => 1
  let U := knits A m J u (0,c)
  let V := knits A m J v (0,c)
  let W := knits A m J w (0,c)
  let a := ties A m u v o J 0
  let a' := ties A m u v o J (unit c)
  let p := ties A m u w o J 0
  let p' := ties A m u w o J (unit c)
  let q := ties A m w v o J 0
  let q' := ties A m w v o J (unit c)
  have k0 : ‖(a : Matrix N N ℂ) - (p * q : Uni N)‖ ≤ blur A m w u J 0 + blur A m w v J 0 := cocycle J 0
  have k1 : ‖(a' : Matrix N N ℂ) - (p' * q' : Uni N)‖ ≤
      blur A m w u J (unit c) + blur A m w v J (unit c) := cocycle J _
  have f1 : ‖(U : Matrix N N ℂ) - (p * W * p'⁻¹ : Uni N)‖ =
      ‖(follow A m w u J (0,c) : Matrix N N ℂ) - (knits A m J u (0,c) : Matrix N N ℂ)‖ := by
    rw [follow_ties,regauge_apply,norm_sub_rev]
    simp only [zero_add]
    rfl
  have f2 : ‖((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ) - (p * (q * V * q'⁻¹) * p'⁻¹ : Uni N)‖ =
      ‖(follow A m w v J (0,c) : Matrix N N ℂ) - (knits A m J v (0,c) : Matrix N N ℂ)‖ := by
    rw [follow_ties',regauge_apply,dist_mul]
    have h := dist_mul q⁻¹ q' W (q * V * q'⁻¹)
    rw [← h]
    simp only [zero_add,inv_inv]
    rw [show q⁻¹ * (q * V * q'⁻¹) * q' = V by group]
  have f3 : ‖((p * (q * V * q'⁻¹) * p'⁻¹ : Uni N) : Matrix N N ℂ) - (a * V * a'⁻¹ : Uni N)‖ ≤
      ‖(a : Matrix N N ℂ) - (p * q : Uni N)‖ + ‖(a' : Matrix N N ℂ) - (p' * q' : Uni N)‖ := by
    have e : p * (q * V * q'⁻¹) * p'⁻¹ = p * q * V * (p' * q')⁻¹ := by group
    have t1 := norm_mul_sub_mul (p * q * V) (p' * q')⁻¹ (a * V) a'⁻¹
    rw [WilsonBend.dist_mul_right,norm_inv_sub_inv] at t1
    rw [e,norm_sub_rev (a : Matrix N N ℂ),norm_sub_rev (a' : Matrix N N ℂ)]
    exact t1
  have t1 := norm_sub_le_norm_sub_add_norm_sub (U : Matrix N N ℂ) ((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ)
    ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ)
    ((p * (q * V * q'⁻¹) * p'⁻¹ : Uni N) : Matrix N N ℂ) ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)
  rw [f1] at t1
  rw [f2] at t2
  change ‖(U : Matrix N N ℂ) - (a * V * a'⁻¹ : Uni N)‖ ≤ _
  unfold cost
  linarith only [t1,t2,f3,k0,k1]

/-! ## The gauge and the links -/

theorem gust_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) (y : Axis → ℤ) :
    gust A m (regauge h w) (regauge h u) j y = gust A m w u j y := by
  refine expect_congr rfl fun b _ => ?_
  rw [follow_regauge,knits_regauge,way_regauge,way_regauge,dist_mul]

theorem blur_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) (y : Axis → ℤ) :
    blur A m (regauge h w) (regauge h u) j y = blur A m w u j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => simp only [blur,ih,gust_regauge]

theorem cost_regauge (h : (Axis → ℤ) → Uni N) :
    cost A m J c (regauge h w) (regauge h u) = cost A m J c w u := by
  rw [cost,blur_regauge,blur_regauge,follow_regauge,knits_regauge,regauge_apply,regauge_apply,
    dist_mul,cost]

theorem mismatch_regauge (h : (Axis → ℤ) → Uni N) :
    mismatch A m J c (regauge h u) (regauge h v) = mismatch A m J c u v := by
  have t (y : Axis → ℤ) : ties A m (regauge h u) (regauge h v) (fun _ => 1) J y =
      h (wide m ^ J • y) * ties A m u v (fun _ => 1) J y * (h (wide m ^ J • y))⁻¹ := by
    have := ties_regauge A m u v (fun _ => 1) h h J y
    simpa only [mul_one,mul_inv_cancel] using this
  rw [mismatch,t,t,knits_regauge,knits_regauge,regauge_apply,regauge_apply,mismatch]
  simp only [zero_add]
  rw [← dist_mul (h (wide m ^ J • 0)) (h (wide m ^ J • unit c))⁻¹ (knits A m J u (0,c))]
  congr 3
  group

end
end Theory.WilsonCocycle
