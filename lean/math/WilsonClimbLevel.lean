import math.WilsonFineLine
import math.WilsonSlack
/-!
# Lines and paths in slices at a distance, with constants which do not depend on the number of colours

The one-step bound (`Slips`) gives bounds for the lines in two slices at the distance s (`Limit.drag_fine`) and for the
paths in a block (`Limit.slack_fine`). Both grow like the root of s, and the constants do not depend on the size of the
matrices.

Both follow from `climb`: let f be a unitary function of the links of one slice (`Flat`). Its change over s steps
(`gap`) is at most 10000 √(2^(n+1) |s|) times its change over one step, taken two levels higher. The change of a path
over one step is at most a constant times the change of the lines over one step, without a loss of a level
(`trail_step`).

The definitions `trail`, `slack`, `Flat`, `gap` and `member` and their translations and reflections are in WilsonSlackA
and WilsonSlackB.
-/

set_option autoImplicit false

namespace Theory.WilsonClimbLevel
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonSlack
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonFineLine Theory.WilsonSize Theory.WilsonSlip
open Theory.WilsonSlackA Theory.WilsonSlackB
open Theory.WilsonOneSide (Rail rise)
open scoped Matrix BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## Unitary matrices -/

section
variable [Nonempty N] (l : ℕ) (p q r s u v : Uni N)

omit [Extra] in
/-- The distance of two unitary matrices, seen from the other ends. -/
theorem level_turn : level l ((v : Matrix N N ℂ) - ((p⁻¹ * u * (q⁻¹)⁻¹ : Uni N) : Matrix N N ℂ)) =
    level l ((u : Matrix N N ℂ) - ((p * v * q⁻¹ : Uni N) : Matrix N N ℂ)) := by
  have e : p * (p⁻¹ * u * (q⁻¹)⁻¹) * q⁻¹ = u := by group
  rw [← level_sides l v (p⁻¹ * u * (q⁻¹)⁻¹) p q⁻¹,e,level_sub_rev]

omit [Extra] in
/-- Two matrices are moved to the other side of a distance. -/
theorem level_swap : level l (((p * q * r⁻¹ : Uni N) : Matrix N N ℂ) - (s : Matrix N N ℂ)) =
    level l ((p : Matrix N N ℂ) - ((s * r * q⁻¹ : Uni N) : Matrix N N ℂ)) := by
  have e1 : p * (q * r⁻¹) = p * q * r⁻¹ := by group
  have e2 : s * r * q⁻¹ * (q * r⁻¹) = s := by group
  rw [← level_right l p (s * r * q⁻¹) (q * r⁻¹),e1,e2]

omit [Extra] in
theorem level_swap_one : level l (((p⁻¹ * q * r * s⁻¹ : Uni N) : Matrix N N ℂ) - 1) =
    level l ((q : Matrix N N ℂ) - ((p * s * r⁻¹ : Uni N) : Matrix N N ℂ)) := by
  have e : p⁻¹ * q * r * s⁻¹ = p⁻¹ * (q * r * s⁻¹) := by group
  rw [e,level_inv_mul_sub,level_swap]

end

/-- The change in the opposite direction has the same size. -/
theorem level_gap_neg [Nonempty N] (l : ℕ) {a : Axis} {m i j : ℕ} {X Z : Axis → ℤ}
    {f : (Cell → Uni N) → (Axis → ℤ) → Uni N} (y : Cell → Uni N) (s : ℤ) :
    level l (gap a m i j Z f y (X + s • unit a) (-s)) = level l (gap a m i j Z f y X s) := by
  rw [gap,gap,poles_neg,poles_neg,add_sub_cancel_right,neg_smul,add_neg_cancel_right,
    add_right_comm X (_ • unit a),add_sub_cancel_right]
  exact level_turn l _ _ _ _

/-! ## The change over many steps -/

section
variable {G : Type} [Group G] [TopologicalSpace G] {R : Colour G N} {a : Axis} {m j : ℕ} {X : Axis → ℤ}

theorem post_rail [IsTopologicalGroup G] (hX : X a = 0) : Rail a (post R a m j X) :=
  ⟨post_cont,post_slab hX,post_turn hX⟩

/-- The products of the poles. -/
theorem rise_poles (t : ℕ) (x : Cell → G) : rise a (post R a m j X) t x = poles a m j (field R x) X t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rise,ih,Nat.cast_succ,poles_succ,post,field_shift,pole_shift,natCast_zsmul]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {a : Axis} {m i j n : ℕ}

/-- **The change over many steps.** It costs two levels, and the constant is universal. -/
theorem climb (h : Limit R ν β P) {Z : Axis → ℤ} {f : (Cell → Uni N) → (Axis → ℤ) → Uni N} (hf : Flat a f)
    (hZ : Z a = 0) {δ : ℝ} (k : Fine P (n+2) (fun x => gap a m i j Z f (field R x) 0 1) δ) (s : ℤ) (X : Axis → ℤ) :
    Fine P n (fun x => gap a m i j Z f (field R x) X s) (10000 * √(2^(n+1) * |(s:ℝ)|) * δ) := by
  have := h.prob
  have ahead (T : ℕ) (X : Axis → ℤ) :
      Fine P n (fun x => gap a m i j Z f (field R x) X T) (10000 * √(2^(n+1) * T) * δ) := by
    have one : Fine P (n+2) (fun x => (f (field R x) 0 : Matrix N N ℂ) - (post R a m i 0 x : Matrix N N ℂ) *
        (f (field R (shift (unit a) x)) 0 : Matrix N N ℂ) * (post R a m j Z x : Matrix N N ℂ)ᴴ) δ := by
      refine k.of_eq fun x => ?_
      rw [gap_one,field_shift,hf.move,zero_add]
      rfl
    have c := h.climb_fine (post_rail (R := R) (m := m) (j := i) (X := 0) (a := a) rfl)
      (post_rail (R := R) (m := m) (j := j) hZ)
      (continuous_subtype_val.comp (hf.cont.comp (field_cont R)))
      (WilsonCarrier.needs_map (flat_slab (R := R) hf) fun u => (u : Matrix N N ℂ)) one T
    refine (c.comp (WilsonInfinite.shift_cont X) (h.translate X)).of_eq fun x => ?_
    simp only [rise_poles,Function.comp_apply,field_shift,hf.move,poles_shift,zero_add]
    rw [gap,natCast_zsmul,add_comm Z X,add_comm (T • unit a) X]
    rfl
  rcases Int.eq_nat_or_neg s with ⟨T,rfl | rfl⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg T)]
    exact ahead T X
  · -- a negative distance is seen from the other end
    rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg T)]
    refine (ahead T (X - (T:ℤ) • unit a)).of_level_eq ((gap_cont hf X (-(T:ℤ))).comp (field_cont R)) fun x => ?_
    have e := level_gap_neg n (a := a) (m := m) (i := i) (j := j) (X := X - (T:ℤ) • unit a) (Z := Z) (f := f)
      (field R x) T
    rwa [sub_add_cancel] at e

/-! ## Transports of a map along a path -/

section
variable [IsProbabilityMeasure P] {x x' : (Cell → G) → Cell → Uni N} {κ : (Cell → G) → (Axis → ℤ) → Uni N} {δ : ℝ}

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- If f is close to g, and p g p'⁻¹ is close to k, then p f p'⁻¹ is close to k. -/
theorem fine_chain {p p' f g k : (Cell → G) → Uni N} (cp : Continuous p) (cp' : Continuous p') (cf : Continuous f)
    (cg : Continuous g) {A B : ℝ} (h1 : Fine P n (fun x => (f x : Matrix N N ℂ) - (g x : Matrix N N ℂ)) A)
    (h2 : Fine P n (fun x => ((p x * g x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) - (k x : Matrix N N ℂ)) B) :
    Fine P n (fun x => ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) - (k x : Matrix N N ℂ)) (A+B) := by
  have c1 : Continuous fun x => ((p x * f x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((cp.mul cf).mul cp'.inv)
  have c2 : Continuous fun x => ((p x * g x * (p' x)⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((cp.mul cg).mul cp'.inv)
  exact ((h1.of_level_eq (c1.sub c2) fun x => level_sides n _ _ _ _).add h2).of_eq fun x =>
    (sub_add_sub_cancel _ _ _).symm

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- A map κ which changes by at most δ along one line changes by at most t δ along t lines. -/
theorem leg_ahead_fine (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    {c : Axis} (h : ∀ v, Fine P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) δ) (v : Axis → ℤ) (t : ℕ) :
    Fine P n (fun ω => ((leg (x ω) v c t * κ ω (v + (t:ℤ) • unit c) *
      (leg (x' ω) v c t)⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) (t * δ) := by
  induction t with
  | zero =>
    have z : ((0:ℕ):ℝ) * δ = 0 := by simp
    rw [z]
    refine Fine.zero.of_eq fun ω => ?_
    rw [Nat.cast_zero,leg_zero,leg_zero,zero_smul,add_zero,one_mul,inv_one,mul_one,sub_self]
  | succ t ih =>
    have l : Continuous fun ω => leg (x ω) v c t := (leg_cont v c t).comp cx
    have l' : Continuous fun ω => leg (x' ω) v c t := (leg_cont v c t).comp cx'
    have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
    have z (e : Cell) : Continuous fun ω => x ω e := (continuous_apply e).comp cx
    have z' (e : Cell) : Continuous fun ω => x' ω e := (continuous_apply e).comp cx'
    let w := v + (t:ℤ) • unit c
    have s := fine_chain (f := fun ω => x ω (w,c) * κ ω (w + unit c) * (x' ω (w,c))⁻¹) l l'
      (((z _).mul (k _)).mul (z' _).inv) (k _) (h w) ih
    refine (s.mono (by push_cast; linarith only)).of_eq fun ω => ?_
    rw [Nat.cast_succ,leg_succ,leg_succ,add_smul,one_smul,← add_assoc]
    congr 2
    dsimp only [w]
    group

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The same for both directions. -/
theorem leg_fine (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    {c : Axis} (h : ∀ v, Fine P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) δ) (v : Axis → ℤ) (t : ℤ) :
    Fine P n (fun ω => ((leg (x ω) v c t * κ ω (v + t • unit c) *
      (leg (x' ω) v c t)⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) (|(t:ℝ)| * δ) := by
  rcases Int.eq_nat_or_neg t with ⟨T,rfl | rfl⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg T)]
    exact leg_ahead_fine cx cx' cκ h v T
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg T)]
    have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
    have c1 := (((leg_cont v c (-(T:ℤ))).comp cx).mul (k (v + (-(T:ℤ)) • unit c))).mul
      ((leg_cont v c (-(T:ℤ))).comp cx').inv
    refine (leg_ahead_fine cx cx' cκ h (v - (T:ℤ) • unit c) T).of_level_eq
      ((continuous_subtype_val.comp c1).sub (continuous_subtype_val.comp (k v))) fun ω => ?_
    rw [leg_neg,leg_neg,level_sub_rev,level_turn,level_sub_rev,sub_add_cancel,neg_smul,← sub_eq_add_neg]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- A map κ which is almost invariant along the lines is almost invariant along paths. -/
theorem trek_fine (cx : Continuous x) (cx' : Continuous x') (cκ : Continuous κ)
    (δ0 : 0 ≤ δ) (h : ∀ c, c ≠ a → ∀ v, Fine P n (fun ω => ((x ω (v,c) * κ ω (v + unit c) *
      (x' ω (v,c))⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) δ) {b : Axis → ℤ}
    (hb : b ∈ brick (others a) m) (l : List Axis) (v : Axis → ℤ) :
    Fine P n (fun ω => ((trek (x ω) b l v * κ ω (v + WilsonKnit.total b l) *
      (trek (x' ω) b l v)⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) (l.length * (m * δ)) := by
  have k (w : Axis → ℤ) : Continuous fun ω => κ ω w := (continuous_apply w).comp cκ
  induction l generalizing v with
  | nil =>
    have z : ((([] : List Axis).length : ℕ) : ℝ) * (m * δ) = 0 := by simp
    rw [z]
    refine Fine.zero.of_eq fun ω => ?_
    simp [trek,WilsonKnit.total]
  | cons c l ih =>
    have t : Fine P n (fun ω => ((leg (x ω) v c (b c) * κ ω (v + b c • unit c) *
        (leg (x' ω) v c (b c))⁻¹ : Uni N) : Matrix N N ℂ) - (κ ω v : Matrix N N ℂ)) (m * δ) := by
      by_cases hc : c = a
      · subst hc
        refine (Fine.zero.mono (by positivity)).of_eq fun ω => ?_
        rw [brick_flat hb,leg_zero,leg_zero,zero_smul,add_zero,one_mul,inv_one,mul_one,sub_self]
      · refine (leg_fine cx cx' cκ (h c hc) v (b c)).mono (mul_le_mul_of_nonneg_right ?_ δ0)
        have i := mem_brick.mp hb c
        rw [if_pos (mem_others.mpr hc)] at i
        rw [abs_le]
        exact ⟨by exact_mod_cast i.1,by exact_mod_cast i.2⟩
    let w := v + b c • unit c
    have s := fine_chain (f := fun ω => trek (x ω) b l w * κ ω (w + WilsonKnit.total b l) *
        (trek (x' ω) b l w)⁻¹) ((leg_cont v c (b c)).comp cx) ((leg_cont v c (b c)).comp cx')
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

/-! ## One step for a path -/

variable {b : Axis → ℤ} {δ : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty N] in
theorem member_cont : Continuous fun x : Cell → G => member a m j (field R x) b :=
  (((trail_cont a m j 0 b).mul (pole_cont a m j _)).mul (trail_cont a m j (unit a) b).inv).comp (field_cont R)

/-- The members of the average are close to the pole of level j. -/
theorem member_fine (h : Limit R ν β P)
    (small : ∀ c, c ≠ a → Fine P n (fun x => gap a m j j (wide m ^ j • unit c)
      (fun y X => cord (others a) m j y X c) (field R x) 0 1) δ) (hb : b ∈ brick (others a) m) :
    Fine P n (fun x => (member a m j (field R x) b : Matrix N N ℂ) - (pole a m j (field R x) 0 : Matrix N N ℂ))
      ((Extra.D+3 : ℕ) * (m * δ)) := by
  have := h.prob
  obtain ⟨c0,hc0⟩ := exists_ne a
  have kn (Z : Axis → ℤ) : Continuous fun x : Cell → G => knits (others a) m j (shift Z (field R x)) :=
    (knits_cont (others a) m j).comp ((WilsonFat.shift_cont Z).comp (field_cont R))
  have kp : Continuous fun (x : Cell → G) (v : Axis → ℤ) => pole a m j (field R x) (wide m ^ j • v) :=
    continuous_pi fun v => (pole_cont a m j _).comp (field_cont R)
  have s := trek_fine (P := P) (n := n) (a := a) (x := fun x => knits (others a) m j (shift 0 (field R x)))
    (x' := fun x => knits (others a) m j (shift (unit a) (field R x)))
    (κ := fun x v => pole a m j (field R x) (wide m ^ j • v)) (kn 0) (kn (unit a)) kp
    (small c0 hc0).nonneg (fun c hc v => ?_) hb (List.finRange _) 0
  · rw [List.length_finRange] at s
    refine s.of_eq fun x => ?_
    rw [total_all,smul_zero,zero_add]
    rfl
  · let W := wide m ^ j • v
    have g := (small c hc).comp (WilsonInfinite.shift_cont W) (h.translate W)
    let f (y : Cell → Uni N) (X : Axis → ℤ) := cord (others a) m j y X c
    have e (x : Cell → G) : gap a m j j (wide m ^ j • unit c) f (field R (shift W x)) 0 1 =
        gap a m j j (wide m ^ j • unit c) f (field R x) W 1 := by
      rw [field_shift,gap_shift (cord_flat hc),zero_add]
    have ev (Z : Axis → ℤ) (e : Cell) : Continuous fun x : Cell → G =>
      knits (others a) m j (shift Z (field R x)) e := (continuous_apply e).comp (kn Z)
    have ep (v : Axis → ℤ) : Continuous fun x : Cell → G =>
      pole a m j (field R x) (wide m ^ j • v) := (continuous_apply v).comp kp
    refine g.of_level_eq ((continuous_subtype_val.comp
      (((ev 0 (v,c)).mul (ep (v + unit c))).mul (ev (unit a) (v,c)).inv)).sub
        (continuous_subtype_val.comp (ep v))) fun x => ?_
    rw [e,level_swap,knits_cord,knits_cord,gap,poles_one,poles_one,zero_add,one_smul,smul_add,
      add_comm (unit a)]

/-- **One step for a path.** The average costs no level. -/
theorem trail_step (h : Limit R ν β P)
    (small : ∀ c, c ≠ a → Fine P n (fun x => gap a m j j (wide m ^ j • unit c)
      (fun y X => cord (others a) m j y X c) (field R x) 0 1) δ) (hb : b ∈ brick (others a) m) :
    Fine P n (fun x => gap a m (j+1) j (wide m ^ j • b) (fun y X => trail a m j y X b)
      (field R x) 0 1) (2 * ((Extra.D+3 : ℕ) * (m * δ))) := by
  have := h.prob
  obtain ⟨c0,hc0⟩ := exists_ne a
  have δ0 := (small c0 hc0).nonneg
  have s := (member_fine h small hb).small.add (exponent_pos n)
    (Small.expect (exponent_pos n) (by positivity : 0 ≤ ((Extra.D+3 : ℕ) : ℝ) * (m * δ)) fun i hi =>
      (member_fine h small (b := i) hi).small)
  refine Fine.of_small ((gap_cont (trail_flat hb) 0 1).comp (field_cont R)) (s.mono (by linarith only)) fun x => ?_
  have e : level n (gap a m (j+1) j (wide m ^ j • b) (fun y X => trail a m j y X b) (field R x) 0 1) =
      level n ((member a m j (field R x) b : Matrix N N ℂ) - (pole a m (j+1) (field R x) 0 : Matrix N N ℂ)) := by
    rw [member,level_swap,gap,poles_one,poles_one,one_smul,zero_add,zero_add]
  have k := level_mid_sub n (s := brick (others a) m) (o := 0) (u := member a m j (field R x))
  rw [← pole_member,member_zero,level_sub_rev] at k
  rw [e]
  exact (level_tri n _ (pole a m j (field R x) 0 : Matrix N N ℂ) _).trans (add_le_add_right k _)

end

/-- The root of 2^n is at most 2^n. -/
theorem root_le (n : ℕ) (s : ℝ) : √(2^n * |s|) ≤ 2^n * √|s| := by
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (Real.sqrt_nonneg _)
  exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

/-- **Lines at the distance s.** The constant is universal. -/
theorem _root_.Theory.WilsonVacuum.Limit.drag_fine [Extra] : ∃ C : ℝ, 0 < C ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → ∀ {m J : ℕ} {C₁ ε x : ℝ}, 0 ≤ x →
      WilsonFineLine.Slips R P m C₁ ε x J → ∀ {a c : Axis}, c ≠ a → ∀ {n : ℕ}, Fit m ε x J n → ∀ (s : ℤ) (X : Axis → ℤ),
      Fine P n (fun y => dragged a c m J (field R y) X s) (C*C₁*((2^n)^2*√x)*√|(s:ℝ)|) := by
  refine ⟨80000,by norm_num,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h m J C₁ ε x x0 slips a c hc n fit s X
  have one := slips a c hc (n+2) (fit.up x0 (by omega))
  have k := climb h (cord_flat (m := m) (j := J) hc) (i := J) (j := J) (Z := wide m ^ J • unit c)
    (by simp [unit_axis,hc]) (one.of_eq fun y => gap_one _ _) s X
  refine (k.mono ?_).of_eq fun y => rfl
  calc 10000 * √(2^(n+1) * |(s:ℝ)|) * (C₁*(2^(n+2)*√x))
      ≤ 10000 * (2^(n+1) * √|(s:ℝ)|) * (C₁*(2^(n+2)*√x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (root_le _ _) (by norm_num)) one.nonneg
    _ = _ := by ring

/-- **Paths at the distance s.** The constant depends on m and on the dimension. Here the bound holds one level
higher. -/
theorem _root_.Theory.WilsonVacuum.Limit.slack_fine [Extra] (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → ∀ {J : ℕ} {C₁ ε x : ℝ}, 0 ≤ x →
      WilsonFineLine.Slips R P m C₁ ε x J → ∀ {a : Axis} {n : ℕ}, Fit m ε x J n → ∀ (s : ℤ) (X : Axis → ℤ),
      ∀ b ∈ brick (others a) m,
      Fine P (n+1) (fun y => (slack a m J (field R y) X b s : Matrix N N ℂ) - 1) (C*C₁*((2^n)^2*√x)*√|(s:ℝ)|) := by
  refine ⟨320000 * (2 * ((Extra.D+3 : ℕ) * m) + 1),by positivity,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h J C₁ ε x x0 slips a n fit s X b hb
  obtain ⟨c0,hc0⟩ := exists_ne a
  have one (c : Axis) (hc : c ≠ a) := slips a c hc (n+3) (fit.up x0 le_rfl)
  have δ0 := (one c0 hc0).nonneg
  have t := trail_step h (fun c hc => (one c hc).of_eq fun y => gap_one _ _) hb
  have k := climb (n := n+1) h (trail_flat hb) (i := J+1) (j := J) (Z := wide m ^ J • b)
    (by simp [brick_flat hb]) t s X
  have := h.prob
  refine (k.mono ?_).of_level_eq ((continuous_subtype_val.comp ((slack_cont a m J X b s).comp (field_cont R))).sub
    continuous_const) fun y => level_swap_one _ _ _ _ _
  set δ := C₁*(2^(n+3)*√x) with hδ
  calc 10000 * √(2^(n+1+1) * |(s:ℝ)|) * (2 * ((Extra.D+3 : ℕ) * (m * δ)))
      ≤ 10000 * (2^(n+1+1) * √|(s:ℝ)|) * (2 * ((Extra.D+3 : ℕ) * (m * δ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (root_le _ _) (by norm_num)) (by positivity)
    _ ≤ 10000 * (2^(n+1+1) * √|(s:ℝ)|) * (2 * ((Extra.D+3 : ℕ) * (m * δ)) + δ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right δ0) (by positivity)
    _ = _ := by rw [hδ]; ring

end
end Theory.WilsonClimbLevel
