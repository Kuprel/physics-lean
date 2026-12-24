import math.WilsonSlackA

/-!
# One step for a path of fat lines

Let the lines of level j in two neighbouring slices, carried by the poles, differ by at most δ in
the norm of L^n. Then the paths through a block differ by at most a constant times δ, where the pole
at the first end is the one of the next level (`trail_step`). Indeed the members of the average,
which defines this pole, differ from each other by at most the sum of the differences of the lines
of the paths.
-/

set_option autoImplicit false

namespace Theory.WilsonSlackB
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonSlack Theory.WilsonSlackA
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## Unitary matrices -/

section
variable (p q r s : Uni N)

omit [Extra] in
/-- Two matrices are moved to the other side of a distance. -/
theorem norm_swap : ‖((p * q * r⁻¹ : Uni N) : Matrix N N ℂ) - s‖ =
    ‖(p : Matrix N N ℂ) - (s * r * q⁻¹ : Uni N)‖ := by
  have e1 : p * (q * r⁻¹) = p * q * r⁻¹ := by group
  have e2 : s * r * q⁻¹ * (q * r⁻¹) = s := by group
  rw [← norm_mul_uni (q * r⁻¹) ((p : Matrix N N ℂ) - (s * r * q⁻¹ : Uni N)),sub_mul,
    ← Submonoid.coe_mul,← Submonoid.coe_mul,e1,e2]

omit [Extra] in
theorem norm_swap_one : ‖((p⁻¹ * q * r * s⁻¹ : Uni N) : Matrix N N ℂ) - 1‖ =
    ‖(q : Matrix N N ℂ) - (p * s * r⁻¹ : Uni N)‖ := by
  rw [← norm_swap,← norm_inv_mul_sub p (q * r * s⁻¹)]
  congr 3
  group

end

/-! ## Lines of the fat lattice -/

section
variable {a c : Axis} {m j : ℕ} {b : Axis → ℤ}

theorem cord_flat (hc : c ≠ a) : Flat (N := N) a fun y X => cord (others a) m j y X c where
  cont := cord_cont _ _ _ _ _
  move Z y X := cord_shift _ _ _ _ _ _ _
  turn y := by rw [cord_reflect_other _ _ _ _ _ hc,negate_zero]
  near := ⟨_,_,by simp [rad_axis],by simp [rad_axis,unit_axis,hc],fun y y' => cord_same⟩

theorem trail_flat (hb : b ∈ brick (others a) m) :
    Flat (N := N) a fun y X => trail a m j y X b where
  cont := trail_cont _ _ _ _ _
  move Z y X := trail_shift _
  turn y := by rw [trail_reflect (brick_flat hb),negate_zero]
  near := ⟨_,_,by simp [rad_axis],by simp [rad_axis],fun y y' => trail_same hb⟩

end

/-- The change over one step. -/
theorem gap_one {a : Axis} {m i j : ℕ} {Z : Axis → ℤ}
    (f : (Cell → Uni N) → (Axis → ℤ) → Uni N) (y : Cell → Uni N) :
    gap a m i j Z f y 0 1 = (f y 0 : Matrix N N ℂ) -
      (pole a m i y 0 * f y (unit a) * (pole a m j y Z)⁻¹ : Uni N) := by
  rw [gap,poles_one,poles_one,one_smul,zero_add,zero_add]

/-! ## Transports of a map along a path -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {P : Measure (Cell → G)} [IsFiniteMeasure P] {n : ℕ}

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- If f is close to g, and p g p'⁻¹ is close to k, then p f p'⁻¹ is close to k. -/
theorem small_chain (hn : 1 ≤ n) {p p' f g k : (Cell → G) → Uni N} (cp : Continuous p)
    (cp' : Continuous p') (cf : Continuous f) (cg : Continuous g) {A B : ℝ}
    (h1 : Small P n (fun x => (f x : Matrix N N ℂ) - g x) A)
    (h2 : Small P n (fun x => ((p x * g x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) - k x) B) :
    Small P n (fun x => ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) - k x) (A+B) := by
  have e (x : Cell → G) : ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) -
      (p x * g x * (p' x)⁻¹ : Uni N) =
        (p x : Matrix N N ℂ) * ((f x : Matrix N N ℂ) - g x) * ((p' x)⁻¹ : Uni N) := by
    rw [mul_sub,sub_mul]
    rfl
  have c1 : Continuous fun x => ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((cp.mul cf).mul cp'.inv)
  have c2 : Continuous fun x => ((p x * g x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((cp.mul cg).mul cp'.inv)
  have s : Small P n (fun x => ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) -
      (p x * g x * (p' x)⁻¹ : Uni N)) A :=
    h1.of_norm_le (WilsonField.cont_int P (c1.sub c2)).aestronglyMeasurable fun x => by
      rw [e,norm_mul_uni,norm_uni_mul]
  exact (s.add hn h2).of_eq fun x => (sub_add_sub_cancel _ _ _).symm

variable {x x' : (Cell → G) → Cell → Uni N} {κ : (Cell → G) → (Axis → ℤ) → Uni N} {δ : ℝ}
  {a : Axis}

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- A map κ which changes by at most δ along one line changes by at most t δ along t lines. -/
theorem leg_ahead_small (hn : 1 ≤ n) (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    {c : Axis} (h : ∀ v, Small P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) δ) (v : Axis → ℤ) (t : ℕ) :
    Small P n (fun ω => ((leg (x ω) v c t * κ ω (v + (t:ℤ) • unit c) *
      (leg (x' ω) v c t)⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) (t * δ) := by
  induction t with
  | zero =>
    have z : ((0:ℕ):ℝ) * δ = 0 := by simp
    rw [z]
    refine Small.zero.of_eq fun ω => ?_
    rw [Nat.cast_zero,leg_zero,leg_zero,zero_smul,add_zero,one_mul,inv_one,mul_one,sub_self]
  | succ t ih =>
    have l : Continuous fun ω => leg (x ω) v c t := (leg_cont v c t).comp cx
    have l' : Continuous fun ω => leg (x' ω) v c t := (leg_cont v c t).comp cx'
    have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
    have z (e : Cell) : Continuous fun ω => x ω e := (continuous_apply e).comp cx
    have z' (e : Cell) : Continuous fun ω => x' ω e := (continuous_apply e).comp cx'
    let w := v + (t:ℤ) • unit c
    have s := small_chain (f := fun ω => x ω (w,c) * κ ω (w + unit c) * (x' ω (w,c))⁻¹) hn l l'
      (((z _).mul (k _)).mul (z' _).inv) (k _) (h w) ih
    refine (s.mono (by push_cast; linarith only)).of_eq fun ω => ?_
    rw [Nat.cast_succ,leg_succ,leg_succ,add_smul,one_smul,← add_assoc]
    congr 2
    dsimp only [w]
    group

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The same for both directions. -/
theorem leg_small (hn : 1 ≤ n) (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    {c : Axis} (h : ∀ v, Small P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) δ) (v : Axis → ℤ) (t : ℤ) :
    Small P n (fun ω => ((leg (x ω) v c t * κ ω (v + t • unit c) *
      (leg (x' ω) v c t)⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) (|(t:ℝ)| * δ) := by
  rcases Int.eq_nat_or_neg t with ⟨T,rfl | rfl⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg T)]
    exact leg_ahead_small hn cx cx' cκ h v T
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg T)]
    have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
    have c1 := (((leg_cont v c (-(T:ℤ))).comp cx).mul (k (v + (-(T:ℤ)) • unit c))).mul
      ((leg_cont v c (-(T:ℤ))).comp cx').inv
    refine (leg_ahead_small hn cx cx' cκ h (v - (T:ℤ) • unit c) T).of_norm_le
      (WilsonField.cont_int P ((continuous_subtype_val.comp c1).sub
        (continuous_subtype_val.comp (k v)))).aestronglyMeasurable fun ω => ?_
    rw [leg_neg,leg_neg,norm_sub_rev,norm_turn,norm_sub_rev,sub_add_cancel,neg_smul,
      ← sub_eq_add_neg]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- A map κ which is almost invariant along the lines is almost invariant along paths. -/
theorem trek_small (hn : 1 ≤ n) (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    (δ0 : 0 ≤ δ) (h : ∀ c, c ≠ a → ∀ v, Small P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) δ) {m : ℕ} {b : Axis → ℤ}
    (hb : b ∈ brick (others a) m) (l : List Axis) (v : Axis → ℤ) :
    Small P n (fun ω => ((trek (x ω) b l v * κ ω (v + WilsonKnit.total b l) *
      (trek (x' ω) b l v)⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) (l.length * (m * δ)) := by
  have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
  induction l generalizing v with
  | nil =>
    have z : ((([] : List Axis).length : ℕ) : ℝ) * (m * δ) = 0 := by simp
    rw [z]
    refine Small.zero.of_eq fun ω => ?_
    simp [trek,WilsonKnit.total]
  | cons c l ih =>
    have t : Small P n (fun ω => ((leg (x ω) v c (b c) * κ ω (v + b c • unit c) *
        (leg (x' ω) v c (b c))⁻¹ : Uni N) : Matrix N N ℂ) - κ ω v) (m * δ) := by
      by_cases hc : c = a
      · subst hc
        refine (Small.zero.mono (by positivity)).of_eq fun ω => ?_
        rw [brick_flat hb,leg_zero,leg_zero,zero_smul,add_zero,one_mul,inv_one,mul_one,sub_self]
      · refine (leg_small hn cx cx' cκ (h c hc) v (b c)).mono ?_
        refine mul_le_mul_of_nonneg_right ?_ δ0
        have i := mem_brick.mp hb c
        rw [if_pos (mem_others.mpr hc)] at i
        rw [abs_le]
        exact ⟨by exact_mod_cast i.1,by exact_mod_cast i.2⟩
    let w := v + b c • unit c
    have s := small_chain (f := fun ω => trek (x ω) b l w * κ ω (w + WilsonKnit.total b l) *
        (trek (x' ω) b l w)⁻¹) hn ((leg_cont v c (b c)).comp cx) ((leg_cont v c (b c)).comp cx')
      ((((trek_cont b l w).comp cx).mul (k _)).mul ((trek_cont b l w).comp cx').inv) (k w) (ih w) t
    refine (s.mono ?_).of_eq fun ω => ?_
    · rw [List.length_cons]
      push_cast
      linarith only
    · have e : v + WilsonKnit.total b (c :: l) = w + WilsonKnit.total b l := by
        rw [WilsonKnit.total,List.map_cons,List.sum_cons,← add_assoc]
        rfl
      rw [e,trek,trek,mul_inv_rev]
      congr 2
      dsimp only [w,Function.comp]
      simp only [mul_assoc]

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {a : Axis} {m j n : ℕ} {b : Axis → ℤ} {δ : ℝ}

theorem trail_zero (y : Cell → Uni N) (X : Axis → ℤ) : trail a m j y X 0 = 1 := way_zero _ _

/-- One member of the average for the pole of the next level. -/
def member (a : Axis) (m j : ℕ) (y : Cell → Uni N) (b : Axis → ℤ) : Uni N :=
  trail a m j y 0 b * pole a m j y (wide m ^ j • b) * (trail a m j y (unit a) b)⁻¹

theorem pole_member (y : Cell → Uni N) :
    pole a m (j+1) y 0 = mid (brick (others a) m) 0 (member a m j y) := by
  rw [pole_trail]
  simp only [zero_add]
  rfl

theorem member_zero (y : Cell → Uni N) : member a m j y 0 = pole a m j y 0 := by
  rw [member,trail_zero,trail_zero,smul_zero,one_mul,inv_one,mul_one]

/-- The members of the average are close to the pole of level j. -/
theorem member_small (h : Limit R ν β P) (hn : 1 ≤ n)
    (small : ∀ c, c ≠ a → Small P n (fun x => gap a m j j (wide m ^ j • unit c)
      (fun y X => cord (others a) m j y X c) (field R x) 0 1) δ) (hb : b ∈ brick (others a) m) :
    Small P n (fun x => (member a m j (field R x) b : Matrix N N ℂ) - pole a m j (field R x) 0)
      ((Extra.D+3 : ℕ) * (m * δ)) := by
  have := h.prob
  obtain ⟨c0,hc0⟩ := exists_ne a
  have kn (Z : Axis → ℤ) : Continuous fun x : Cell → G =>
      knits (others a) m j (shift Z (field R x)) :=
    (knits_cont (others a) m j).comp ((WilsonFat.shift_cont Z).comp (field_cont R))
  have kp : Continuous fun (x : Cell → G) (v : Axis → ℤ) =>
      pole a m j (field R x) (wide m ^ j • v) :=
    continuous_pi fun v => (pole_cont a m j _).comp (field_cont R)
  have s := trek_small (P := P) (x := fun x => knits (others a) m j (shift 0 (field R x)))
    (x' := fun x => knits (others a) m j (shift (unit a) (field R x)))
    (κ := fun x v => pole a m j (field R x) (wide m ^ j • v)) hn (kn 0) (kn (unit a)) kp
    (small c0 hc0).nonneg (fun c hc v => ?_) hb (List.finRange _) 0
  · rw [List.length_finRange] at s
    refine s.of_eq fun x => ?_
    rw [total_all,smul_zero,zero_add]
    rfl
  · let W := wide m ^ j • v
    have g := (small c hc).comp (h.translate W)
    let f (y : Cell → Uni N) (X : Axis → ℤ) := cord (others a) m j y X c
    have e (x : Cell → G) : gap a m j j (wide m ^ j • unit c) f (field R (shift W x)) 0 1 =
        gap a m j j (wide m ^ j • unit c) f (field R x) W 1 := by
      rw [field_shift,gap_shift (cord_flat hc),zero_add]
    have ev (Z : Axis → ℤ) (e : Cell) : Continuous fun x : Cell → G =>
      knits (others a) m j (shift Z (field R x)) e := (continuous_apply e).comp (kn Z)
    have ep (v : Axis → ℤ) : Continuous fun x : Cell → G =>
      pole a m j (field R x) (wide m ^ j • v) := (continuous_apply v).comp kp
    refine g.of_norm_le (WilsonField.cont_int P ((continuous_subtype_val.comp
      (((ev 0 (v,c)).mul (ep (v + unit c))).mul (ev (unit a) (v,c)).inv)).sub
        (continuous_subtype_val.comp (ep v)))).aestronglyMeasurable fun x => ?_
    rw [e,norm_swap,knits_cord,knits_cord,gap,poles_one,poles_one,zero_add,one_smul,smul_add,
      add_comm (unit a)]

/-- **One step for a path.** -/
theorem trail_step (h : Limit R ν β P) (hn : 1 ≤ n)
    (small : ∀ c, c ≠ a → Small P n (fun x => gap a m j j (wide m ^ j • unit c)
      (fun y X => cord (others a) m j y X c) (field R x) 0 1) δ) (hb : b ∈ brick (others a) m) :
    Small P n (fun x => gap a m (j+1) j (wide m ^ j • b) (fun y X => trail a m j y X b)
      (field R x) 0 1) (2 * ((Extra.D+3 : ℕ) * (m * δ))) := by
  have := h.prob
  obtain ⟨c0,hc0⟩ := exists_ne a
  have δ0 := (small c0 hc0).nonneg
  have s := (member_small h hn small hb).norm.add hn
    (Small.expect hn (by positivity : 0 ≤ ((Extra.D+3 : ℕ) : ℝ) * (m * δ)) fun i hi =>
      (member_small h hn small (b := i) hi).norm)
  refine (s.mono (by linarith only)).of_le (WilsonField.cont_int P
    ((gap_cont (trail_flat hb) 0 1).comp (field_cont R))).aestronglyMeasurable fun x => ?_
  have e : ‖gap a m (j+1) j (wide m ^ j • b) (fun y X => trail a m j y X b) (field R x) 0 1‖ =
      ‖(member a m j (field R x) b : Matrix N N ℂ) - pole a m (j+1) (field R x) 0‖ := by
    rw [member,norm_swap,gap,poles_one,poles_one,one_smul,zero_add,zero_add]
  have k := norm_mid_sub (s := brick (others a) m) (o := 0) (u := member a m j (field R x))
  rw [← pole_member,member_zero] at k
  rw [e,← sub_sub_sub_cancel_right _ _ (pole a m j (field R x) 0 : Matrix N N ℂ)]
  exact (norm_sub_le _ _).trans (add_le_add_right k _)

end

end
end Theory.WilsonSlackB
