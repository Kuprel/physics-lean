import math.WilsonLevelFine
import math.WilsonLevelMid
import math.WilsonCocycleBox

/-!
# Comparison of two fields through a third one, in the normalised norms

This is the version of `WilsonCocycle` and `WilsonCocycleBox` for the norms `level n`, whose constants do not
depend on the size of the matrices. The averaged maps `ties` between two fields u and v differ from the product of
the maps between u and w and between w and v by at most `blur w u + blur w v` (`cocycle`). The blur is built from
the squares of the distances between the paths of w in the frames of u and the paths of u on the lower levels.
These distances are taken in the norm of level n+1. So the distance between the lines of u and v is at most `cost
w u + cost w v` (`mismatch_le`). The functions `mismatch` and `cost` are continuous, they do not depend on the
gauge, and they use only the links in the box of the line.
-/

set_option autoImplicit false

namespace Theory.WilsonCocycleLevel
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.TraceMatrix Theory.WilsonLevel
open Theory.WilsonCocycle (follow_ties follow_ties' low_unit high_unit mean_cont)
open scoped Matrix BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m n : ℕ)

/-- The mean of the squares of the distances between the paths in a block. -/
def gust (w u : Cell → Uni N) (j : ℕ) (y : Axis → ℤ) : ℝ :=
  𝔼 b ∈ brick A m, level (n+1) (((way (follow A m w u j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
    ((way (knits A m j u) (wide m • y) b : Uni N) : Matrix N N ℂ))^2

/-- The error of the product of two averaged maps. -/
def blur (w u : Cell → Uni N) : ℕ → (Axis → ℤ) → ℝ
  | 0,_ => 0
  | j+1,y => 2 * blur w u j (wide m • y) + 𝔼 b ∈ brick A m, blur w u j (wide m • y + b) +
      13 * gust A m n w u j y

/-- The distance between the lines of u and v of level J from 0 in the direction c. -/
def mismatch (J : ℕ) (c : Axis) (u v : Cell → Uni N) : ℝ :=
  level n ((knits A m J u (0,c) : Matrix N N ℂ) - ((ties A m u v (fun _ => 1) J 0 * knits A m J v (0,c) *
    (ties A m u v (fun _ => 1) J (unit c))⁻¹ : Uni N) : Matrix N N ℂ))

/-- The cost of the comparison of u with w. -/
def cost (J : ℕ) (c : Axis) (w u : Cell → Uni N) : ℝ :=
  level n ((follow A m w u J (0,c) : Matrix N N ℂ) - (knits A m J u (0,c) : Matrix N N ℂ)) +
    blur A m n w u J 0 + blur A m n w u J (unit c)

variable {A m n} {u v w : Cell → Uni N}

theorem gust_nonneg (j : ℕ) (y : Axis → ℤ) : 0 ≤ gust A m n w u j y :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem blur_nonneg (j : ℕ) (y : Axis → ℤ) : 0 ≤ blur A m n w u j y := by
  induction j generalizing y with
  | zero => exact le_rfl
  | succ j ih =>
    exact add_nonneg (add_nonneg (mul_nonneg two_pos.le (ih _)) (expect_nonneg fun _ _ => ih _))
      (mul_nonneg (by norm_num) (gust_nonneg j y))

/-! ## The averaged maps -/

section
variable [Nonempty N]

/-- **The averaged maps are almost multiplicative.** -/
theorem cocycle (j : ℕ) (y : Axis → ℤ) : level n ((ties A m u v (fun _ => 1) j y : Matrix N N ℂ) -
    ((ties A m u w (fun _ => 1) j y * ties A m w v (fun _ => 1) j y : Uni N) : Matrix N N ℂ)) ≤
      blur A m n w u j y + blur A m n w v j y := by
  induction j generalizing y with
  | zero => simp [ties,blur,level_zero]
  | succ j ih =>
    let o : (Axis → ℤ) → Uni N := fun _ => 1
    let r := rung m (knits A m j u) (knits A m j v) (ties A m u v o j) y
    let p := rung m (knits A m j u) (knits A m j w) (ties A m u w o j) y
    let q := rung m (knits A m j w) (knits A m j v) (ties A m w v o j) y
    have hs : (brick A m).Nonempty := ⟨0,zero_brick⟩
    have rp (b : Axis → ℤ) : level n ((r b : Matrix N N ℂ) - ((p b * q b : Uni N) : Matrix N N ℂ)) ≤
        blur A m n w u j (wide m • y + b) + blur A m n w v j (wide m • y + b) := by
      have e : p b * q b = way (knits A m j u) (wide m • y) b *
          (ties A m u w o j (wide m • y + b) * ties A m w v o j (wide m • y + b)) *
            (way (knits A m j v) (wide m • y) b)⁻¹ := by
        simp only [p,q,rung]
        group
      rw [e]
      exact (level_sides n _ _ _ _).trans_le (ih _)
    have p0 (b : Axis → ℤ) : level (n+1) ((p b : Matrix N N ℂ) - (p 0 : Matrix N N ℂ)) =
        level (n+1) (((way (follow A m w u j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
          ((way (knits A m j u) (wide m • y) b : Uni N) : Matrix N N ℂ)) := by
      rw [follow_ties,way_regauge,level_sub_rev (n+1) (_ : Matrix N N ℂ) (way (knits A m j u) _ b : Uni N)]
      have h := level_sides (n+1) (way (knits A m j u) (wide m • y) b) (ties A m u w o j (wide m • y) *
        way (knits A m j w) (wide m • y) b * (ties A m u w o j (wide m • y + b))⁻¹) 1
          (ties A m u w o j (wide m • y + b) * (way (knits A m j w) (wide m • y) b)⁻¹)
      rw [← h]
      congr 3
      · simp only [p,rung]
        group
      · simp only [p,rung,way_zero,add_zero]
        group
    have q0 (b : Axis → ℤ) : level (n+1) ((q b : Matrix N N ℂ) - (q 0 : Matrix N N ℂ)) =
        level (n+1) (((way (follow A m w v j) (wide m • y) b : Uni N) : Matrix N N ℂ) -
          ((way (knits A m j v) (wide m • y) b : Uni N) : Matrix N N ℂ)) := by
      rw [follow_ties',way_regauge]
      have h := level_sides (n+1) ((ties A m w v o j (wide m • y))⁻¹ * way (knits A m j w) (wide m • y) b *
        ((ties A m w v o j (wide m • y + b))⁻¹)⁻¹) (way (knits A m j v) (wide m • y) b)
          (ties A m w v o j (wide m • y)) (way (knits A m j v) (wide m • y) b)⁻¹
      rw [← h]
      congr 3
      · simp only [q,rung]
        group
      · simp only [q,rung,way_zero,add_zero]
        group
    have a1 := level_mid_lip (s := brick A m) (o := 0) (u := r) (v := fun b => p b * q b) n hs
    have a2 := level_mid_pair (s := brick A m) (o := 0) (p := p) (q := q) n hs
    simp only [p0,q0] at a2
    have a3 := expect_le_expect (s := brick A m) fun b _ => rp b
    rw [expect_add_distrib] at a3
    have a4 := rp 0
    rw [add_zero] at a4
    have t := level_tri n ((mid (brick A m) 0 r : Uni N) : Matrix N N ℂ)
      ((mid (brick A m) 0 fun b => p b * q b : Uni N) : Matrix N N ℂ)
      ((mid (brick A m) 0 p * mid (brick A m) 0 q : Uni N) : Matrix N N ℂ)
    change level n (((mid (brick A m) 0 r : Uni N) : Matrix N N ℂ) -
      ((mid (brick A m) 0 p * mid (brick A m) 0 q : Uni N) : Matrix N N ℂ)) ≤
        2 * blur A m n w u j (wide m • y) + 𝔼 b ∈ brick A m, blur A m n w u j (wide m • y + b) +
          13 * gust A m n w u j y + (2 * blur A m n w v j (wide m • y) +
            𝔼 b ∈ brick A m, blur A m n w v j (wide m • y + b) + 13 * gust A m n w v j y)
    unfold gust
    linarith only [t,a1,a2,a3,a4]

/-! ## The distance of the lines -/

variable {J : ℕ} {c : Axis}

theorem mismatch_nonneg : 0 ≤ mismatch A m n J c u v := level_nonneg _ _

theorem cost_nonneg : 0 ≤ cost A m n J c w u :=
  add_nonneg (add_nonneg (level_nonneg _ _) (blur_nonneg _ _)) (blur_nonneg _ _)

/-- **The comparison of two fields through a third one.** -/
theorem mismatch_le : mismatch A m n J c u v ≤ cost A m n J c w u + cost A m n J c w v := by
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
  have k0 : level n ((a : Matrix N N ℂ) - ((p * q : Uni N) : Matrix N N ℂ)) ≤
      blur A m n w u J 0 + blur A m n w v J 0 := cocycle J 0
  have k1 : level n ((a' : Matrix N N ℂ) - ((p' * q' : Uni N) : Matrix N N ℂ)) ≤
      blur A m n w u J (unit c) + blur A m n w v J (unit c) := cocycle J _
  have f1 : level n ((U : Matrix N N ℂ) - ((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ)) =
      level n ((follow A m w u J (0,c) : Matrix N N ℂ) - (knits A m J u (0,c) : Matrix N N ℂ)) := by
    rw [follow_ties,regauge_apply,level_sub_rev]
    simp only [zero_add]
    rfl
  have f2 : level n (((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ) -
      ((p * (q * V * q'⁻¹) * p'⁻¹ : Uni N) : Matrix N N ℂ)) =
      level n ((follow A m w v J (0,c) : Matrix N N ℂ) - (knits A m J v (0,c) : Matrix N N ℂ)) := by
    rw [follow_ties',regauge_apply,level_sides]
    have h := level_sides n W (q * V * q'⁻¹) q⁻¹ q'
    rw [← h]
    simp only [zero_add,inv_inv]
    rw [show q⁻¹ * (q * V * q'⁻¹) * q' = V by group]
  have f3 : level n (((p * (q * V * q'⁻¹) * p'⁻¹ : Uni N) : Matrix N N ℂ) - ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)) ≤
      level n ((a : Matrix N N ℂ) - ((p * q : Uni N) : Matrix N N ℂ)) +
        level n ((a' : Matrix N N ℂ) - ((p' * q' : Uni N) : Matrix N N ℂ)) := by
    have e : p * (q * V * q'⁻¹) * p'⁻¹ = p * q * V * (p' * q')⁻¹ := by group
    have t1 := level_mul_sub_mul n (p * q * V) (p' * q')⁻¹ (a * V) a'⁻¹
    rw [level_right,level_inv_sub_inv] at t1
    rw [e,level_sub_rev n (a : Matrix N N ℂ),level_sub_rev n (a' : Matrix N N ℂ)]
    exact t1
  have t1 := level_tri n (U : Matrix N N ℂ) ((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ)
    ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)
  have t2 := level_tri n ((p * W * p'⁻¹ : Uni N) : Matrix N N ℂ)
    ((p * (q * V * q'⁻¹) * p'⁻¹ : Uni N) : Matrix N N ℂ) ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)
  rw [f1] at t1
  rw [f2] at t2
  change level n ((U : Matrix N N ℂ) - ((a * V * a'⁻¹ : Uni N) : Matrix N N ℂ)) ≤ _
  unfold cost
  linarith only [t1,t2,f3,k0,k1]

/-! ## The gauge -/

theorem gust_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) (y : Axis → ℤ) :
    gust A m n (regauge h w) (regauge h u) j y = gust A m n w u j y := by
  refine expect_congr rfl fun b _ => ?_
  rw [follow_regauge,knits_regauge,way_regauge,way_regauge,level_sides]

theorem blur_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) (y : Axis → ℤ) :
    blur A m n (regauge h w) (regauge h u) j y = blur A m n w u j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => simp only [blur,ih,gust_regauge]

theorem cost_regauge (h : (Axis → ℤ) → Uni N) :
    cost A m n J c (regauge h w) (regauge h u) = cost A m n J c w u := by
  rw [cost,blur_regauge,blur_regauge,follow_regauge,knits_regauge,regauge_apply,regauge_apply,
    level_sides,cost]

theorem mismatch_regauge (h : (Axis → ℤ) → Uni N) :
    mismatch A m n J c (regauge h u) (regauge h v) = mismatch A m n J c u v := by
  have t (y : Axis → ℤ) : ties A m (regauge h u) (regauge h v) (fun _ => 1) J y =
      h (wide m ^ J • y) * ties A m u v (fun _ => 1) J y * (h (wide m ^ J • y))⁻¹ := by
    have := ties_regauge A m u v (fun _ => 1) h h J y
    simpa only [mul_one,mul_inv_cancel] using this
  rw [mismatch,t,t,knits_regauge,knits_regauge,regauge_apply,regauge_apply,mismatch]
  simp only [zero_add]
  rw [← level_sides n (knits A m J u (0,c)) _ (h (wide m ^ J • 0)) (h (wide m ^ J • unit c))⁻¹]
  congr 3
  group

end

/-! ## The links -/

section
variable {u' v' w' : Cell → Uni N}

theorem gust_same {j : ℕ} {y : Axis → ℤ} (h : Same (low A m (j+1) y) (high A m (j+1) y) w w')
    (k : Same (low A m (j+1) y) (high A m (j+1) y) u u') : gust A m n w u j y = gust A m n w' u' j y := by
  refine expect_congr rfl fun b hb => ?_
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have l1 : wide m • y - rad A m ≤ wide m • y := sub_le_self _ r0
  have l2 : wide m • y ≤ wide m • y + rad A m := le_add_of_nonneg_right r0
  have l3 : wide m • y - rad A m ≤ wide m • y + b := by
    rw [sub_eq_add_neg]
    exact add_le_add_right b1 _
  have l4 : wide m • y + b ≤ wide m • y + rad A m := add_le_add_right b2 _
  have s1 : Same (wide m • y - rad A m) (wide m • y + rad A m) (follow A m w u j) (follow A m w' u' j) :=
    fun f hf => follow_same (h.mono (low_le j hf.1) (le_high j hf.2))
      (k.mono (low_le j hf.1) (le_high j hf.2))
  have s2 : Same (wide m • y - rad A m) (wide m • y + rad A m) (knits A m j u) (knits A m j u') :=
    fun f hf => knits_same (k.mono (low_le j hf.1) (le_high j hf.2))
  rw [way_same s1 l1 l2 l3 l4,way_same s2 l1 l2 l3 l4]

theorem blur_same {j : ℕ} {y : Axis → ℤ} (h : Same (low A m j y) (high A m j y) w w')
    (k : Same (low A m j y) (high A m j y) u u') : blur A m n w u j y = blur A m n w' u' j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
    have one (b : Axis → ℤ) (hb : b ∈ brick A m) : blur A m n w u j (wide m • y + b) =
        blur A m n w' u' j (wide m • y + b) := by
      obtain ⟨b1,b2⟩ := brick_rad hb
      have l3 : wide m • y - rad A m ≤ wide m • y + b := by
        rw [sub_eq_add_neg]
        exact add_le_add_right b1 _
      have l4 : wide m • y + b ≤ wide m • y + rad A m := add_le_add_right b2 _
      exact ih (h.mono (low_le j l3) (le_high j l4)) (k.mono (low_le j l3) (le_high j l4))
    have z := one 0 zero_brick
    rw [add_zero] at z
    rw [blur,blur,z,expect_congr rfl one,gust_same h k]

variable {J : ℕ} {c : Axis}

theorem cost_same (h : Same (low A m J 0) (high A m J (unit c)) w w')
    (k : Same (low A m J 0) (high A m J (unit c)) u u') : cost A m n J c w u = cost A m n J c w' u' := by
  have e : (0 : Axis → ℤ) + unit c = unit c := zero_add _
  rw [cost,cost,follow_same (e := (0,c)) (w' := w') (x' := u') (by rwa [e]) (by rwa [e]),
    knits_same (e := (0,c)) (y := u') (by rwa [e]),
    blur_same (y := 0) (h.mono le_rfl high_unit) (k.mono le_rfl high_unit),
    blur_same (y := unit c) (h.mono low_unit le_rfl) (k.mono low_unit le_rfl)]

theorem mismatch_same (h : Same (low A m J 0) (high A m J (unit c)) u u')
    (k : Same (low A m J 0) (high A m J (unit c)) v v') :
    mismatch A m n J c u v = mismatch A m n J c u' v' := by
  have e : (0 : Axis → ℤ) + unit c = unit c := zero_add _
  rw [mismatch,mismatch,knits_same (e := (0,c)) (y := u') (by rwa [e]),
    knits_same (e := (0,c)) (x := v) (y := v') (by rwa [e]),
    ties_same (v := 0) (h.mono le_rfl high_unit) (k.mono le_rfl high_unit) fun _ _ _ => rfl,
    ties_same (v := unit c) (h.mono low_unit le_rfl) (k.mono low_unit le_rfl) fun _ _ _ => rfl]

end

/-! ## Continuity -/

section
variable (A m n) {X : Type*} [TopologicalSpace X] {f g : X → Cell → Uni N}

theorem gust_cont (hf : Continuous f) (hg : Continuous g) (j : ℕ) (y : Axis → ℤ) :
    Continuous fun x => gust A m n (f x) (g x) j y := by
  refine mean_cont _ fun b => ?_
  have a := (way_cont (wide m • y) b).comp (follow_cont A m hf hg j)
  have b := (way_cont (wide m • y) b).comp ((knits_cont A m j).comp hg)
  exact (level_cont (n+1) ((continuous_subtype_val.comp a).sub (continuous_subtype_val.comp b))).pow 2

theorem blur_cont (hf : Continuous f) (hg : Continuous g) (j : ℕ) (y : Axis → ℤ) :
    Continuous fun x => blur A m n (f x) (g x) j y := by
  induction j generalizing y with
  | zero => exact continuous_const
  | succ j ih =>
    exact (((ih _).const_mul 2).add (mean_cont _ fun b => ih _)).add
      ((gust_cont A m n hf hg j y).const_mul 13)

theorem cost_cont (hf : Continuous f) (hg : Continuous g) (J : ℕ) (c : Axis) :
    Continuous fun x => cost A m n J c (f x) (g x) := by
  have a : Continuous fun x => (follow A m (f x) (g x) J (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp (follow_cont A m hf hg J))
  have b : Continuous fun x => (knits A m J (g x) (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp ((knits_cont A m J).comp hg))
  exact ((level_cont n (a.sub b)).add (blur_cont A m n hf hg J 0)).add (blur_cont A m n hf hg J (unit c))

theorem mismatch_cont (hf : Continuous f) (hg : Continuous g) (J : ℕ) (c : Axis) :
    Continuous fun x => mismatch A m n J c (f x) (g x) := by
  have t := ties_cont A m hf hg (k := fun _ _ => 1) continuous_const J
  have t0 : Continuous fun x => ties A m (f x) (g x) (fun _ => 1) J 0 := (continuous_apply _).comp t
  have t1 : Continuous fun x => ties A m (f x) (g x) (fun _ => 1) J (unit c) :=
    (continuous_apply _).comp t
  have a : Continuous fun x => (knits A m J (f x) (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp ((knits_cont A m J).comp hf))
  have b : Continuous fun x => knits A m J (g x) (0,c) :=
    (continuous_apply (0,c)).comp ((knits_cont A m J).comp hg)
  have p : Continuous fun x => ((ties A m (f x) (g x) (fun _ => 1) J 0 * knits A m J (g x) (0,c) *
      (ties A m (f x) (g x) (fun _ => 1) J (unit c))⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((t0.mul b).mul t1.inv)
  exact level_cont n (a.sub p)

end

end
end Theory.WilsonCocycleLevel
