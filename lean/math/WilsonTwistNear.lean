import math.WilsonFineLine
import math.WilsonTwistOrder
/-!
# The two families of lines for a field which is calm near a site, in the normalised norms

`Quiet q a m j y c ε` says that in the gauges `comb`, `base` and `lift` all lines near the site 0 are close to 1 in
the norm of level q, with a bound ε which may depend on the height over the sites of level j. Then the difference of
the two lines of level j+1 is, up to a term of the second order, the mean over the sites of a block of the sums of the
differences of level j along the line plus the mean defect of the paths along the axis (`twist_near`). The
second-order terms are products, so the fields must be quiet one level higher.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistFine
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonSlack Theory.WilsonTwist
open Theory.WilsonTwistStep Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel Theory.WilsonFineLine
open Theory.WilsonBend Theory.WilsonTwistOrder
open scoped Matrix BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- In the gauges `comb`, `base` and `lift` all lines near the site 0 are close to 1 in the norm of level q. -/
structure Quiet (q : ℕ) (a : Axis) (m j : ℕ) (y : Cell → Uni N) (c : Axis) (ε : ℤ → ℝ) : Prop where
  sym : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, level q (off (hubs m j y (v,c))) ≤ ε s
  typ : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, level q (off (frames a m j y (v,c))) ≤ ε s
  thin : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, c ≠ a → level q (off (thins a m j y s (v,c))) ≤ ε s
  first : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m → level q (off (slack a m j y 0 0 (wide m ^ j * t + s))) ≤ ε s
  last : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m →
    level q (off (slack a m j y (wide m ^ j • wide m • unit c) 0 (wide m ^ j * t + s))) ≤ ε s
  far : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m → ∀ b ∈ brick (others a) m,
    level q (off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1)))) ≤ ε s

section
variable [Nonempty N] {q : ℕ} {a c : Axis} {m j : ℕ} {y : Cell → Uni N} {ε : ℤ → ℝ} {ρ : ℝ} {s : ℤ}
  {b : Axis → ℤ} {i : (Axis → ℤ) × ℤ}

/-! ## The paths of a quiet field -/

namespace Quiet

theorem pos (h : Quiet q a m j y c ε) (hs : s ∈ stretch m j) : 0 ≤ ε s :=
  (level_nonneg _ _).trans (h.sym s hs 0 zero_brick a)

/-- A path in the slice at the height i₂. -/
theorem slice_off (h : Quiet q a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) {v : Axis → ℤ}
    (hv : v ∈ brick univ (2*m+1)) :
    level q (off (way (thins a m j y i.2) (v + i.1 a • unit a) (Function.update i.1 a 0))) ≤
      Fintype.card Axis * m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨n1,n2,_⟩ := slice_near (a := a) h1 hv
  have e : v + i.1 a • unit a + Function.update i.1 a 0 = v + i.1 := by rw [add_assoc,update_add]
  rw [mul_assoc]
  refine way_level q (h.pos h2) (fun k => ?_) (fun w hw c' hc' => h.thin _ h2 w hw c' fun k => ?_) n2 (by rwa [e])
  · exact brick_abs (update_brick h1 a) k
  · subst k
    simp at hc'

theorem road_off (h : Quiet q a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) {v : Axis → ℤ}
    (hv : v ∈ brick univ (2*m+1))
    (hs : level q (off (slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2))) ≤ ε i.2) :
    level q (off (path a m j y v i)) ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨_,n2,n3⟩ := slice_near (a := a) h1 hv
  have p := h.pos h2
  have a1 : level q (off (leg (frames a m j y) v a (i.1 a))) ≤ |((i.1 a : ℤ) : ℝ)| * ε i.2 :=
    leg_level q _ fun t t0 t1 => h.typ _ h2 _ (brick_mid n3 (mem_univ a) (by
      have r := brick_abs n2 a
      simpa [unit] using r) t0 t1.le) a
  have a2 : |((i.1 a : ℤ) : ℝ)| * ε i.2 ≤ m * ε i.2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast brick_abs h1 a) p
  have a3 := h.slice_off hi hv
  have a4 := mul_le_mul_of_nonneg_right (bulk_path m) p
  have a5 : level q (off (lift a m j y i.2 (v + i.1 a • unit a) *
      (slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2))⁻¹ *
        (lift a m j y i.2 (v + i.1 a • unit a))⁻¹)) ≤ ε i.2 := by
    rw [level_off_conj,level_off_inv]
    exact hs
  rw [path_split]
  refine (level_off_mul _ _ _).trans ((add_le_add (level_off_mul _ _ _) a3).trans ?_)
  linarith only [a1,a2,a4,a5]

theorem first_off (h : Quiet q a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    level q (off (path a m j y 0 i)) ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  refine h.road_off hi zero_brick ?_
  rw [smul_zero]
  exact h.first _ h2 _ (brick_abs h1 a)

theorem last_off (h : Quiet q a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    level q (off (path a m j y (wide m • unit c) i)) ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  exact h.road_off hi (lane_near c m) (h.last _ h2 _ (brick_abs h1 a))

/-- The path of symmetric lines at the end of the line of level j+1. -/
theorem ends_off (h : Quiet q a m j y c ε) (hb : b ∈ brick univ m) (hs : s ∈ stretch m j) :
    level q (off (way (hubs m j y) (wide m • unit c) b)⁻¹) ≤ bulk m * ε s := by
  obtain ⟨n1,_,n3⟩ := slice_near (a := a) hb (lane_near c m)
  have p := h.pos hs
  rw [level_off_inv]
  refine (way_level q p (fun k => brick_abs hb k) (fun w hw c' _ => h.sym _ hs w hw c') n3 n1).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by linarith only [Nat.cast_nonneg (α := ℝ) m] :
    (Fintype.card Axis * m : ℝ) ≤ Fintype.card Axis * m + m + 1).trans (bulk_path m)) p

theorem gap_off (h : Quiet q a m j y a ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    level q (off (gap a m j y i)) ≤ ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have e (u w : Uni N) : level q (off (w⁻¹ * u * w)) = level q (off u) := by
    have k := level_off_conj q u w⁻¹
    rwa [inv_inv] at k
  rw [gap,e,level_off_conj,level_off_inv]
  exact h.far _ h2 _ (brick_abs h1 a) _ (update_brick h1 a)

/-! ## The lines of type a as averages -/

theorem thin_mean (h : Quiet (q+1) a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) {v : Axis → ℤ} (hv : v ∈ brick univ (3*m+1)) :
    level q (𝔼 s ∈ stretch m j, off (thins a m j y s (v,c)) - off (frames a m j y (v,c))) ≤ 8 * ρ^2 := by
  have k := (Germ.mid (zero_stretch m j) (fun s hs => h.pos hs) h0 h2 zero_le_one le_rfl fun s hs =>
    Germ.self (by rw [one_mul]; exact h.thin s hs v hv c hc)).line
  rw [← frames_mid hc,level_sub_rev] at k
  exact k.trans_eq (by ring)

/-! ## The sum of the differences along a line -/

theorem drift_near (h : Quiet (q+1) a m j y c ε) (h0 : ε 0 ≤ ρ) (hb : b ∈ brick univ m) :
    level q (∑ k ∈ range (2*m+1), (off (frames a m j y (b + (k:ℤ) • unit c,c)) -
      off (hubs m j y (b + (k:ℤ) • unit c,c)))) ≤
        level q (drift a m j c y (wide m ^ j • b)) + 4 * bulk m^2 * ρ^2 := by
  have z := zero_stretch m j
  have δ0 := h.pos z
  let g (k : ℕ) : Uni N := leg (hubs m j y) b c k
  let D (k : ℕ) : Matrix N N ℂ := off (frames a m j y (b + (k:ℤ) • unit c,c)) -
    off (hubs m j y (b + (k:ℤ) • unit c,c))
  have B0 : (0:ℝ) ≤ (2*m+1 : ℕ) := Nat.cast_nonneg _
  have hg (k : ℕ) (hk : k ≤ 2*m+1) : level (q+1) (off (g k)) ≤ (2*m+1 : ℕ) * ε 0 :=
    (leg_level_nat (q+1) k fun i hi => h.sym 0 z _ (row_near hb c (by omega)) c).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) δ0)
  have hD (k : ℕ) (hk : k < 2*m+1) : level (q+1) (D k) ≤ 2 * ε 0 := by
    have p := h.typ 0 z _ (row_near hb c hk) c
    have r := h.sym 0 z _ (row_near hb c hk) c
    exact (level_sub _ _ _).trans (by linarith only [p,r])
  have s : ∑ k ∈ range (2*m+1), (g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ =
      (comb m j y b : Matrix N N ℂ) * drift a m j c y (wide m ^ j • b) * (comb m j y b : Matrix N N ℂ)ᴴ := by
    rw [drift,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have x1 : b + ((k+1 : ℕ) : ℤ) • unit c = b + (k:ℤ) • unit c + unit c := by
      rw [Nat.cast_succ,add_smul,one_smul,add_assoc]
    have x2 : wide m ^ j • b + ((k:ℤ) * wide m ^ j) • unit c = wide m ^ j • (b + (k:ℤ) • unit c) := by
      rw [smul_add,smul_smul,mul_comm (k:ℤ)]
    have e1 : g k = comb m j y b * leg (knits univ m j y) b c k * (comb m j y (b + (k:ℤ) • unit c))⁻¹ :=
      leg_regauge _ _ _ _ _
    have e2 : g (k+1) = comb m j y b * leg (knits univ m j y) b c (k+1 : ℕ) *
        (comb m j y (b + (k:ℤ) • unit c + unit c))⁻¹ := by
      rw [← x1]
      exact leg_regauge _ _ _ _ _
    have e3 : D k = (comb m j y (b + (k:ℤ) • unit c) : Matrix N N ℂ) *
        ((twist a m j c y (wide m ^ j • (b + (k:ℤ) • unit c)) : Matrix N N ℂ) -
          (hub m j c y (wide m ^ j • (b + (k:ℤ) • unit c)) : Matrix N N ℂ)) *
        (comb m j y (b + (k:ℤ) • unit c + unit c) : Matrix N N ℂ)ᴴ := by
      change off _ - off _ = _
      rw [off_sub,frames_twist,hubs_hub,Submonoid.coe_mul,Submonoid.coe_mul,Submonoid.coe_mul,
        Submonoid.coe_mul,WilsonCayley.coe_inv,Matrix.mul_sub,Matrix.sub_mul]
    rw [e1,e2,e3,carry_between,relay_leg,relay_leg,x2]
  have t : ∑ k ∈ range (2*m+1), D k =
      ∑ k ∈ range (2*m+1), (g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ -
        ∑ k ∈ range (2*m+1), ((g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ - D k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => (sub_sub_cancel _ _).symm
  have u : level q (∑ k ∈ range (2*m+1),
      ((g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ - D k)) ≤ 4 * bulk m^2 * ρ^2 := by
    refine (level_sum _ _ _).trans ((sum_le_sum (g := fun _ => 4 * (2*m+1 : ℕ) * ε 0^2) fun k hk => ?_).trans ?_)
    · have hk' := mem_range.mp hk
      have p := hg k hk'.le
      have r := hg (k+1) hk'
      have w := mul_le_mul (add_le_add p r) (hD k hk') (level_nonneg _ _) (by positivity)
      exact (level_between _ _ _ _).trans (w.trans_eq (by ring))
    · rw [sum_const,card_range,nsmul_eq_mul]
      have p := pow_le_pow_left₀ B0 (bulk_wide m) 2
      have r := pow_le_pow_left₀ δ0 h0 2
      calc ((2*m+1 : ℕ) : ℝ) * (4 * (2*m+1 : ℕ) * ε 0^2) = 4 * (((2*m+1 : ℕ) : ℝ)^2 * ε 0^2) := by ring
        _ ≤ 4 * (bulk m^2 * ρ^2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul p r (sq_nonneg _) (sq_nonneg _)) ?_
            norm_num
        _ = _ := by ring
  change level q (∑ k ∈ range (2*m+1), D k) ≤ _
  rw [t]
  refine (level_sub _ _ _).trans (add_le_add (le_of_eq ?_) u)
  rw [s,level_mul_star,level_uni_mul]

/-! ## The lines of level j+1 to the first order -/

/-- The change of gauge at the first end of the line. -/
theorem first_germ (h : Quiet (q+1) a m j y c ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Germ q (3*bulk m) (8*bulk m^2+0) ρ (mid (brick univ m ×ˢ stretch m j) (0,0) (path a m j y 0))
      (𝔼 i ∈ brick univ m ×ˢ stretch m j, off (path a m j y 0 i)) :=
  Germ.mid (δ := fun i => ε i.2) (base_index m j) (fun _ hi => h.pos (mem_product.mp hi).2) h0
    ((expect_height m j fun s => ε s^2).trans_le h2) (zero_le_one.trans (bulk_one m)) le_rfl
      fun _ hi => Germ.self (h.first_off hi)

/-- The symmetric line of level j+1. -/
theorem level_hub (h : Quiet (q+1) a m j y c ε) (h0 : ε 0 ≤ ρ) :
    Germ q (6*bulk m) (34*bulk m^2) ρ (hub m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹)
      (𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)) := by
  have z := zero_stretch m j
  have K0 : 0 ≤ bulk m := zero_le_one.trans (bulk_one m)
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have T := Germ.mid (s := brick univ m) (o := 0) zero_brick (δ := fun _ => ε 0) (ρ := ρ)
    (fun _ _ => h.pos z) h0 ((expect_const ⟨0,zero_brick⟩ _).trans_le
      (pow_le_pow_left₀ (h.pos z) h0 2)) (add_nonneg K0 K0) (by positivity)
    fun b hb => (row_germ q (h.pos z) hb fun v hv => h.sym 0 z v hv c).mul (Germ.self (h.ends_off hb z))
  rw [hub_path]
  exact T.mono ρ0 (le_of_eq (by ring)) (le_of_eq (by ring))

/-- The line of type a in a direction different from a. -/
theorem level_other (h : Quiet (q+1) a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Germ q (36*bulk m) (1036*bulk m^2) ρ
      (twist a m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹)
      (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (thins a m j y i.2 (i.1 + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) i.1)⁻¹)) := by
  have z := zero_stretch m j
  have K0 : 0 ≤ bulk m := zero_le_one.trans (bulk_one m)
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have S0 := first_germ h h0 h2
  have S1 := Germ.mid (δ := fun i => ε i.2) (base_index m j)
    (fun _ hi => h.pos (mem_product.mp hi).2) h0 ((expect_height m j fun s => ε s^2).trans_le h2)
    (add_nonneg K0 K0) (by positivity) fun i hi => (Germ.self (h.last_off hi)).mul
      (Germ.self (h.ends_off (mem_product.mp hi).1 (mem_product.mp hi).2))
  have M := fun i hi => ((Germ.self (h.first_off (i := i) hi)).mul
    (row_germ q (h.pos (mem_product.mp hi).2) (mem_product.mp hi).1 fun v hv =>
      h.thin _ (mem_product.mp hi).2 v hv c hc)).mul (Germ.self (h.last_off hi)).inv
  have inner := fun s hs => Germ.mid (s := brick (others a) m) (o := 0) zero_brick
    (δ := fun _ => ε (rest m j s)) (ρ := ε (rest m j s)) (fun _ _ => h.pos (rest_mem m j s)) le_rfl
    (expect_const ⟨0,zero_brick⟩ _).le (by positivity) (by positivity)
    fun b hb => M (glue a m j s b) (glue_mem hs hb)
  have P := Germ.mid (zero_stretch m (j+1)) (δ := fun s => ε (rest m j s)) (ρ := ρ)
    (fun s _ => h.pos (rest_mem m j s)) (by rw [rest_zero]; exact h0)
    ((expect_rest m j fun s => ε s^2).trans_le h2) (by positivity) (by positivity) inner
  rw [twist_parts,spin_first,frame_other a m j y c hc,spin_path]
  refine (((S0.inv.mul P).mul S1).mono ρ0 (le_of_eq (by ring)) (le_of_eq (by ring))).congr ?_
  rw [expect_glue a m j fun i => off (path a m j y 0 i) +
    ∑ k ∈ range (2*m+1), off (thins a m j y i.2 (i.1 + (k:ℤ) • unit c,c)) +
      -off (path a m j y (wide m • unit c) i),← expect_neg_distrib,← expect_add_distrib,
    ← expect_add_distrib]
  exact expect_congr rfl fun i _ => by abel

/-- The line of type a in the direction a. -/
theorem level_along (h : Quiet (q+1) a m j y a ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Germ q (36*bulk m) (1036*bulk m^2) ρ
      (twist a m (j+1) a y 0 * (comb m j y (wide m • unit a))⁻¹)
      (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (frames a m j y (i.1 + (k:ℤ) • unit a,a)) +
          off (gap a m j y i) + off (way (hubs m j y) (wide m • unit a) i.1)⁻¹)) := by
  have z := zero_stretch m j
  have K1 := bulk_one m
  have K0 : 0 ≤ bulk m := zero_le_one.trans K1
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have S0 := first_germ h h0 h2
  have S1 := Germ.mid (δ := fun i => ε i.2) (base_index m j)
    (fun _ hi => h.pos (mem_product.mp hi).2) h0 ((expect_height m j fun s => ε s^2).trans_le h2)
    (by positivity) (by positivity) fun i hi => (((Germ.self (h.first_off hi)).mul
      (row_germ q (h.pos (mem_product.mp hi).2) (mem_product.mp hi).1 fun v hv =>
        h.typ _ (mem_product.mp hi).2 v hv a)).mul (Germ.self (n := bulk m) ((h.gap_off hi).trans
          (le_mul_of_one_le_left (h.pos (mem_product.mp hi).2) K1)))).mul
            (Germ.self (h.ends_off (mem_product.mp hi).1 (mem_product.mp hi).2))
  have e : base a m j y 0 * frame a m (j+1) y 0 a * (base a m j y (wide m • unit a))⁻¹ *
      mid (brick univ m ×ˢ stretch m j) (0,0) (fun i => path a m j y (wide m • unit a) i *
        (way (hubs m j y) (wide m • unit a) i.1)⁻¹) =
      mid (brick univ m ×ˢ stretch m j) (0,0) fun i => path a m j y 0 i *
        leg (frames a m j y) i.1 a (wide m) * gap a m j y i *
          (way (hubs m j y) (wide m • unit a) i.1)⁻¹ := by
    rw [← mid_left]
    refine congrArg _ (funext fun i => ?_)
    rw [← mul_assoc,frame_along]
  rw [twist_parts,spin_first,spin_path,mul_assoc,e]
  have K2 := sq_nonneg (bulk m)
  refine ((S0.inv.mul S1).mono ρ0 (by linarith only [K0]) (by nlinarith only [K2])).congr ?_
  rw [← expect_neg_distrib,← expect_add_distrib]
  exact expect_congr rfl fun i _ => by abel

/-! ## The difference of the two lines -/

/-- The mean defect over the paths in a slice. -/
theorem gap_mean (h : Quiet (q+1) a m j y a ε) (hs : s ∈ stretch m (j+1)) :
    level q (𝔼 b ∈ brick (others a) m, off (gap a m j y (glue a m j s b))) ≤
      level q (𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))) +
        (2*bulk m+1) * ε (rest m j s)^2 := by
  let v : Axis → ℤ := wide m • unit a + turns m j s • unit a
  have e : ∀ b ∈ brick (others a) m, off (gap a m j y (glue a m j s b)) =
      off ((way (thins a m j y (rest m j s)) v b)⁻¹ * (lift a m j y (rest m j s) v *
        (slack a m j y (s • unit a) b (wide m ^ (j+1)))⁻¹ * (lift a m j y (rest m j s) v)⁻¹) *
          way (thins a m j y (rest m j s)) v b) := fun b hb => by
    have z := slice_zero hb
    rw [gap,glue_step a m j b s z,glue_slice a m j b s z,glue_axis a m j b s z]
    rfl
  have p := h.pos (rest_mem m j s)
  rw [expect_congr rfl e]
  refine level_conj_mean q ⟨0,zero_brick⟩ _ (fun b hb => ?_) fun b hb => ?_
  · have z := slice_zero hb
    have k := h.slice_off (glue_mem hs hb) (lane_near a m)
    rw [glue_slice a m j b s z,glue_axis a m j b s z] at k
    exact k.trans (mul_le_mul_of_nonneg_right
      ((by linarith only [Nat.cast_nonneg (α := ℝ) m] : (Fintype.card Axis * m : ℝ) ≤
        Fintype.card Axis * m + m + 1).trans (bulk_path m)) p)
  · have k := h.far _ (rest_mem m j s) _ (turns_le hs) b hb
    rwa [turns_rest] at k

theorem order_other (h : Quiet (q+1) a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    level q (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (thins a m j y i.2 (i.1 + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) i.1)⁻¹) -
      𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)) ≤
      𝔼 b ∈ brick univ m, level q (drift a m j c y (wide m ^ j • b)) + 12 * bulk m^2 * ρ^2 := by
  have K1 := bulk_one m
  have ho : (stretch m j).Nonempty := ⟨0,zero_stretch m j⟩
  have hb0 : (brick univ m : Finset (Axis → ℤ)).Nonempty := ⟨0,zero_brick⟩
  rw [expect_product,← expect_sub_distrib]
  refine (level_mean _ _ _).trans ?_
  have one : ∀ b ∈ brick univ m, level q (𝔼 s ∈ stretch m j,
      (∑ k ∈ range (2*m+1), off (thins a m j y s (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹) -
      (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)) ≤
      level q (drift a m j c y (wide m ^ j • b)) + 12 * bulk m^2 * ρ^2 := fun b hb => by
    have e : 𝔼 s ∈ stretch m j,
        (∑ k ∈ range (2*m+1), off (thins a m j y s (b + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) b)⁻¹) -
        (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) b)⁻¹) =
        ∑ k ∈ range (2*m+1), (𝔼 s ∈ stretch m j, off (thins a m j y s (b + (k:ℤ) • unit c,c)) -
          off (frames a m j y (b + (k:ℤ) • unit c,c))) +
        ∑ k ∈ range (2*m+1), (off (frames a m j y (b + (k:ℤ) • unit c,c)) -
          off (hubs m j y (b + (k:ℤ) • unit c,c))) := by
      rw [expect_add_distrib,expect_const ho,expect_sum_comm,sum_sub_distrib,sum_sub_distrib]
      abel
    have p : level q (∑ k ∈ range (2*m+1),
        (𝔼 s ∈ stretch m j, off (thins a m j y s (b + (k:ℤ) • unit c,c)) -
          off (frames a m j y (b + (k:ℤ) • unit c,c)))) ≤ (2*m+1 : ℕ) * (8 * ρ^2) := by
      refine (level_sum _ _ _).trans ((sum_le_sum fun k hk =>
        thin_mean h hc h0 h2 (row_near hb c (mem_range.mp hk))).trans_eq ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
    have d := drift_near h h0 hb
    have r := mul_le_mul_of_nonneg_right (bulk_wide m) (by positivity : 0 ≤ 8 * ρ^2)
    have t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans K1) K1)
      (by positivity : 0 ≤ 8 * ρ^2)
    rw [e]
    refine (level_add _ _ _).trans ?_
    nlinarith only [p,d,r,t]
  refine (expect_le_expect one).trans_eq ?_
  rw [expect_add_distrib,expect_const hb0]

theorem order_along (h : Quiet (q+1) a m j y a ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    level q (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (frames a m j y (i.1 + (k:ℤ) • unit a,a)) +
          off (gap a m j y i) + off (way (hubs m j y) (wide m • unit a) i.1)⁻¹) -
      𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit a,a)) +
        off (way (hubs m j y) (wide m • unit a) b)⁻¹)) ≤
      𝔼 b ∈ brick univ m, level q (drift a m j a y (wide m ^ j • b)) +
        𝔼 s ∈ stretch m (j+1),
          level q (𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))) +
        12 * bulk m^2 * ρ^2 := by
  have K1 := bulk_one m
  have hb0 : (brick univ m : Finset (Axis → ℤ)).Nonempty := ⟨0,zero_brick⟩
  have p : level q (𝔼 b ∈ brick univ m, ∑ k ∈ range (2*m+1),
      (off (frames a m j y (b + (k:ℤ) • unit a,a)) - off (hubs m j y (b + (k:ℤ) • unit a,a)))) ≤
      𝔼 b ∈ brick univ m, level q (drift a m j a y (wide m ^ j • b)) + 4 * bulk m^2 * ρ^2 := by
    refine (level_mean _ _ _).trans ((expect_le_expect fun b hb => drift_near h h0 hb).trans_eq ?_)
    rw [expect_add_distrib,expect_const hb0]
  have d : level q (𝔼 s ∈ stretch m (j+1), 𝔼 b ∈ brick (others a) m,
      off (gap a m j y (glue a m j s b))) ≤ 𝔼 s ∈ stretch m (j+1),
        level q (𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))) +
          (2*bulk m+1) * ρ^2 := by
    refine (level_mean _ _ _).trans ((expect_le_expect fun s hs => gap_mean h hs).trans ?_)
    rw [expect_add_distrib,← mul_expect,expect_rest m j fun s => ε s^2]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (by linarith only [K1])) _
  have r : (2*bulk m+1) * ρ^2 ≤ 3 * bulk m^2 * ρ^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [K1]) (sq_nonneg ρ)
  have t : 0 ≤ bulk m^2 * ρ^2 := by positivity
  rw [order_parts]
  refine (level_add _ _ _).trans ?_
  linarith only [p,d,r,t]

end Quiet

end

/-- **One level for a quiet field.** Let ρ² be a bound for ε(0)² and for the mean of the ε(s)². The difference of the
two lines of level j+1 is at most the mean over the sites of a block of the sums of the differences of level j along
the line, plus the mean defect of the paths along the axis, plus a multiple of ρ². -/
theorem twist_near [Nonempty N] {q : ℕ} {a c : Axis} {m j : ℕ} {y : Cell → Uni N} {ε : ℤ → ℝ} {ρ : ℝ}
    (h : Quiet (q+1) a m j y c ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    level q (skewed a c m (j+1) y 0) ≤ 𝔼 b ∈ brick univ m, level q (drift a m j c y (wide m ^ j • b)) +
      𝔼 s ∈ stretch m (j+1),
        level q (𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))) +
      2000 * bulk m^2 * ρ^2 := by
  have H := (h.level_hub h0).line
  have t : 0 ≤ bulk m^2 * ρ^2 := by positivity
  have n0 : 0 ≤ 𝔼 s ∈ stretch m (j+1),
      level q (𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))) :=
    expect_nonneg fun _ _ => level_nonneg _ _
  have key {L L' : Matrix N N ℂ} {u v : Uni N} {A B C : ℝ} (h1 : level q (off u - L) ≤ A)
      (h2 : level q (off v - L') ≤ B) (h3 : level q (L - L') ≤ C) :
      level q ((u : Matrix N N ℂ) - (v : Matrix N N ℂ)) ≤ A + B + C := by
    have e : (u : Matrix N N ℂ) - (v : Matrix N N ℂ) = (off u - L) - (off v - L') + (L - L') := by
      rw [← off_sub]
      abel
    rw [e]
    exact (level_add _ _ _).trans (add_le_add ((level_sub _ _ _).trans (add_le_add h1 h2)) h3)
  rw [skewed,← level_right q _ _ (comb m j y (wide m • unit c))⁻¹]
  by_cases hc : c = a
  · subst hc
    refine (key (h.level_along h0 h2).line H (h.order_along h0 h2)).trans ?_
    linarith only [t]
  · refine (key (h.level_other hc h0 h2).line H (h.order_other hc h0 h2)).trans ?_
    linarith only [t,n0]

end
end Theory.WilsonTwistFine
