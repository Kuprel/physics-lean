import math.WilsonTwistE

/-!
# One level for a calm field

Let y be a field which is calm near the site 0 with the bounds ε(s) at the height s, and let ρ²
be a bound for ε(0)² and for the mean of the ε(s)². Then the difference of the two lines of level
j+1 is the mean over the sites of a block of the sums of the differences of level j along the line,
plus the mean defect of the paths along the axis, up to a multiple of ρ² (`twist_close`). In the
proof all other terms of the first order cancel, because the change of gauge at both ends of the
line is the average over the same paths.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend
open Theory.WilsonSlack Theory.WilsonFoldChain Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

theorem Jet.congr {n l δ : ℝ} {u : Uni N} {L L' : Matrix N N ℂ} (h : Jet n l δ u L) (e : L = L') :
    Jet n l δ u L' := e ▸ h

/-! ## Conjugations -/

/-- A difference which is carried along two paths. -/
theorem carry_between (A P Q R R' : Uni N) (D : Matrix N N ℂ) :
    ((A * R * P⁻¹ : Uni N) : Matrix N N ℂ) * ((P : Matrix N N ℂ) * D * (Q : Matrix N N ℂ)ᴴ) *
        ((A * R' * Q⁻¹ : Uni N) : Matrix N N ℂ)ᴴ =
      (A : Matrix N N ℂ) * ((R : Matrix N N ℂ) * D * (R' : Matrix N N ℂ)ᴴ) *
        (A : Matrix N N ℂ)ᴴ := by
  have p := star_mul_coe P
  have q := star_mul_coe Q
  rw [Submonoid.coe_mul,Submonoid.coe_mul,Submonoid.coe_mul,Submonoid.coe_mul,
    WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc _ = (A : Matrix N N ℂ) * R * ((P : Matrix N N ℂ)ᴴ * P) * D * ((Q : Matrix N N ℂ)ᴴ * Q) *
        (R' : Matrix N N ℂ)ᴴ * (A : Matrix N N ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [p,q,Matrix.mul_one,Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- The mean of conjugated matrices u_i⁻¹ is minus the mean of the u_i up to the second order. -/
theorem conj_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {W u : ι → Uni N} (g : Uni N)
    {κ δ : ℝ} (hW : ∀ i ∈ s, ‖off (W i)‖ ≤ κ * δ) (hu : ∀ i ∈ s, ‖off (u i)‖ ≤ δ) :
    ‖𝔼 i ∈ s, off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i)‖ ≤
      ‖𝔼 i ∈ s, off (u i)‖ + (2*κ+1) * δ^2 := by
  have one : ∀ i ∈ s, ‖off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) +
      (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ‖ ≤ (2*κ+1) * δ^2 := fun i hi => by
    have e : off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) +
        (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ =
        (off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) - off (g * (u i)⁻¹ * g⁻¹)) +
          (g : Matrix N N ℂ) * (off (u i)⁻¹ + off (u i)) * (g : Matrix N N ℂ)ᴴ := by
      rw [off_conj (u i)⁻¹ g,Matrix.mul_add,Matrix.add_mul]
      abel
    have a := off_conj_near (g * (u i)⁻¹ * g⁻¹) (W i)
    rw [norm_off_conj,norm_off_inv] at a
    have b := (off_inv_near (u i)).trans (pow_le_pow_left₀ (norm_nonneg _) (hu i hi) 2)
    have c : ‖(g : Matrix N N ℂ) * (off (u i)⁻¹ + off (u i)) * (g : Matrix N N ℂ)ᴴ‖ ≤ δ^2 := by
      rw [norm_mul_star,norm_uni_mul]
      exact b
    have d := mul_le_mul (hW i hi) (hu i hi) (norm_nonneg _) ((norm_nonneg _).trans (hW i hi))
    rw [e]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ 2 * (κ * δ * δ) + δ^2 := by linarith only [a,c,d]
      _ = _ := by ring
  have e : 𝔼 i ∈ s, off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) =
      𝔼 i ∈ s, (off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) +
        (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ) -
      (g : Matrix N N ℂ) * (𝔼 i ∈ s, off (u i)) * (g : Matrix N N ℂ)ᴴ := by
    rw [expect_add_distrib,mul_expect,expect_mul,add_sub_cancel_right]
  rw [e,add_comm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mean _).trans (Finset.expect_le hs one)
  · rw [norm_mul_star,norm_uni_mul]

variable [Extra] {a c : Axis} {m j : ℕ} {y : Cell → Uni N} {ε : ℤ → ℝ} {ρ : ℝ}

/-! ## The lines of type a as averages -/

theorem frames_mid (hc : c ≠ a) (v : Axis → ℤ) :
    frames a m j y (v,c) = mid (stretch m j) 0 fun s => thins a m j y s (v,c) := by
  change base a m j y v * frame a m j y (wide m ^ j • v) c * (base a m j y (v + unit c))⁻¹ = _
  rw [frame,ite_eq_right hc,← mid_mul]
  refine congrArg _ (funext fun s => ?_)
  have e := knits_cord (others a) m j y (s • unit a) c v
  change _ = lift a m j y s v * knits (others a) m j (shift (s • unit a) y) (v,c) *
    (lift a m j y s (v + unit c))⁻¹
  rw [e,lift,lift,smul_add,add_comm (s • unit a)]
  group

theorem thin_mean (h : Calm a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) {v : Axis → ℤ} (hv : v ∈ brick univ (3*m+1)) :
    ‖𝔼 s ∈ stretch m j, off (thins a m j y s (v,c)) - off (frames a m j y (v,c))‖ ≤ 8 * ρ^2 := by
  have k := (Jet.mid (zero_stretch m j) (fun s hs => h.pos hs) h0 h2 zero_le_one le_rfl fun s hs =>
    Jet.self (by rw [one_mul]; exact h.thin s hs v hv c hc)).line
  rw [← frames_mid hc,norm_sub_rev] at k
  exact k.trans_eq (by ring)

/-! ## The sum of the differences along a line -/

/-- The sum of the differences of level j along a line of level j+1, carried to the site X. -/
def drift (a : Axis) (m j : ℕ) (c : Axis) (y : Cell → Uni N) (X : Axis → ℤ) : Matrix N N ℂ :=
  ∑ i ∈ range (2*m+1), (relay (hub m j c) c (wide m ^ j) y X i : Matrix N N ℂ) *
    ((twist a m j c y (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ) -
      (hub m j c y (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ)) *
    (relay (hub m j c) c (wide m ^ j) y X (i+1) : Matrix N N ℂ)ᴴ

theorem relay_leg (b : Axis → ℤ) (k : ℕ) :
    relay (hub m j c) c (wide m ^ j) y (wide m ^ j • b) k = leg (knits univ m j y) b c k := by
  have e := leg_shift (knits univ m j y) 0 c b k
  rw [zero_add] at e
  rw [← e]
  refine leg_congr (fun t => ?_) k
  have f := knits_cord univ m j y 0 c (0 + t • unit c + b)
  rw [shift_zero,zero_add,zero_add] at f
  change hub m j c y (wide m ^ j • b + wide m ^ j • (0 + t • unit c)) =
    knits univ m j y (0 + t • unit c + b,c)
  rw [zero_add,f,← smul_add,add_comm b,hub]

theorem drift_near (h : Calm a m j y c ε) (h0 : ε 0 ≤ ρ) {b : Axis → ℤ} (hb : b ∈ brick univ m) :
    ‖∑ k ∈ range (2*m+1), (off (frames a m j y (b + (k:ℤ) • unit c,c)) -
      off (hubs m j y (b + (k:ℤ) • unit c,c)))‖ ≤
        ‖drift a m j c y (wide m ^ j • b)‖ + 4 * bulk m^2 * ρ^2 := by
  have z := zero_stretch m j
  have δ0 := h.pos z
  let g (k : ℕ) : Uni N := leg (hubs m j y) b c k
  let D (k : ℕ) : Matrix N N ℂ := off (frames a m j y (b + (k:ℤ) • unit c,c)) -
    off (hubs m j y (b + (k:ℤ) • unit c,c))
  have B0 : (0:ℝ) ≤ (2*m+1 : ℕ) := Nat.cast_nonneg _
  have hg (k : ℕ) (hk : k ≤ 2*m+1) : ‖off (g k)‖ ≤ (2*m+1 : ℕ) * ε 0 :=
    (leg_jet δ0 k fun i hi => h.sym 0 z _ (row_near hb c (by omega)) c).size.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) δ0)
  have hD (k : ℕ) (hk : k < 2*m+1) : ‖D k‖ ≤ 2 * ε 0 := by
    have p := h.typ 0 z _ (row_near hb c hk) c
    have q := h.sym 0 z _ (row_near hb c hk) c
    exact (norm_sub_le _ _).trans (by linarith only [p,q])
  have s : ∑ k ∈ range (2*m+1), (g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ =
      (comb m j y b : Matrix N N ℂ) * drift a m j c y (wide m ^ j • b) *
        (comb m j y b : Matrix N N ℂ)ᴴ := by
    rw [drift,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have x1 : b + ((k+1 : ℕ) : ℤ) • unit c = b + (k:ℤ) • unit c + unit c := by
      rw [Nat.cast_succ,add_smul,one_smul,add_assoc]
    have x2 : wide m ^ j • b + ((k:ℤ) * wide m ^ j) • unit c =
        wide m ^ j • (b + (k:ℤ) • unit c) := by
      rw [smul_add,smul_smul,mul_comm (k:ℤ)]
    have e1 : g k = comb m j y b * leg (knits univ m j y) b c k *
        (comb m j y (b + (k:ℤ) • unit c))⁻¹ := leg_regauge _ _ _ _ _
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
        ∑ k ∈ range (2*m+1),
          ((g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ - D k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => (sub_sub_cancel _ _).symm
  have u : ‖∑ k ∈ range (2*m+1),
      ((g k : Matrix N N ℂ) * D k * (g (k+1) : Matrix N N ℂ)ᴴ - D k)‖ ≤ 4 * bulk m^2 * ρ^2 := by
    refine (norm_sum_le_of_le _ (n := fun _ => 4 * (2*m+1 : ℕ) * ε 0^2) fun k hk => ?_).trans ?_
    · have hk' := mem_range.mp hk
      have p := hg k hk'.le
      have q := hg (k+1) hk'
      have r := mul_le_mul (add_le_add p q) (hD k hk') (norm_nonneg _) (by positivity)
      exact (between_near _ _ _).trans (r.trans_eq (by ring))
    · rw [sum_const,card_range,nsmul_eq_mul]
      have p := pow_le_pow_left₀ B0 (bulk_wide m) 2
      have q := pow_le_pow_left₀ δ0 h0 2
      calc ((2*m+1 : ℕ) : ℝ) * (4 * (2*m+1 : ℕ) * ε 0^2) =
            4 * (((2*m+1 : ℕ) : ℝ)^2 * ε 0^2) := by ring
        _ ≤ 4 * (bulk m^2 * ρ^2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul p q (sq_nonneg _) (sq_nonneg _)) ?_
            norm_num
        _ = _ := by ring
  change ‖∑ k ∈ range (2*m+1), D k‖ ≤ _
  rw [t]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) u)
  rw [s,norm_mul_star,norm_uni_mul]

/-! ## The lines of level j+1 to the first order -/

theorem base_index (m j : ℕ) : ((0,0) : (Axis → ℤ) × ℤ) ∈ brick univ m ×ˢ stretch m j :=
  mem_product.mpr ⟨zero_brick,zero_stretch m j⟩

/-- The change of gauge at the first end of the line. -/
theorem first_jet (h : Calm a m j y c ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Jet (3*bulk m) (8*bulk m^2+0) ρ (mid (brick univ m ×ˢ stretch m j) (0,0) (path a m j y 0))
      (𝔼 i ∈ brick univ m ×ˢ stretch m j, off (path a m j y 0 i)) :=
  Jet.mid (δ := fun i => ε i.2) (base_index m j) (fun _ hi => h.pos (mem_product.mp hi).2) h0
    ((expect_height m j fun s => ε s^2).trans_le h2) (zero_le_one.trans (bulk_one m)) le_rfl
      fun _ hi => Jet.self (h.first_off hi)

/-- The symmetric line of level j+1. -/
theorem level_hub (h : Calm a m j y c ε) (h0 : ε 0 ≤ ρ) :
    Jet (6*bulk m) (34*bulk m^2) ρ (hub m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹)
      (𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)) := by
  have z := zero_stretch m j
  have K0 : 0 ≤ bulk m := zero_le_one.trans (bulk_one m)
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have T := Jet.mid (s := brick univ m) (o := 0) zero_brick (δ := fun _ => ε 0) (ρ := ρ)
    (fun _ _ => h.pos z) h0 ((expect_const ⟨0,zero_brick⟩ _).trans_le
      (pow_le_pow_left₀ (h.pos z) h0 2)) (add_nonneg K0 K0) (by positivity)
    fun b hb => (row_jet (h.pos z) hb fun v hv => h.sym 0 z v hv c).mul
      (Jet.self (h.ends_off hb z))
  rw [hub_path]
  exact T.mono ρ0 (le_of_eq (by ring)) (le_of_eq (by ring))

/-- The line of type a in a direction different from a. -/
theorem level_other (h : Calm a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Jet (36*bulk m) (1036*bulk m^2) ρ
      (twist a m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹)
      (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (thins a m j y i.2 (i.1 + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) i.1)⁻¹)) := by
  have z := zero_stretch m j
  have K0 : 0 ≤ bulk m := zero_le_one.trans (bulk_one m)
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have S0 := first_jet h h0 h2
  have S1 := Jet.mid (δ := fun i => ε i.2) (base_index m j)
    (fun _ hi => h.pos (mem_product.mp hi).2) h0 ((expect_height m j fun s => ε s^2).trans_le h2)
    (add_nonneg K0 K0) (by positivity) fun i hi => (Jet.self (h.last_off hi)).mul
      (Jet.self (h.ends_off (mem_product.mp hi).1 (mem_product.mp hi).2))
  have M := fun i hi => ((Jet.self (h.first_off (i := i) hi)).mul
    (row_jet (h.pos (mem_product.mp hi).2) (mem_product.mp hi).1 fun v hv =>
      h.thin _ (mem_product.mp hi).2 v hv c hc)).mul (Jet.self (h.last_off hi)).inv
  have inner := fun s hs => Jet.mid (s := brick (others a) m) (o := 0) zero_brick
    (δ := fun _ => ε (rest m j s)) (ρ := ε (rest m j s)) (fun _ _ => h.pos (rest_mem m j s)) le_rfl
    (expect_const ⟨0,zero_brick⟩ _).le (by positivity) (by positivity)
    fun b hb => M (glue a m j s b) (glue_mem hs hb)
  have P := Jet.mid (zero_stretch m (j+1)) (δ := fun s => ε (rest m j s)) (ρ := ρ)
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
theorem level_along (h : Calm a m j y a ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    Jet (36*bulk m) (1036*bulk m^2) ρ
      (twist a m (j+1) a y 0 * (comb m j y (wide m • unit a))⁻¹)
      (𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (frames a m j y (i.1 + (k:ℤ) • unit a,a)) +
          off (gap a m j y i) + off (way (hubs m j y) (wide m • unit a) i.1)⁻¹)) := by
  have z := zero_stretch m j
  have K1 := bulk_one m
  have K0 : 0 ≤ bulk m := zero_le_one.trans K1
  have ρ0 : 0 ≤ ρ := (h.pos z).trans h0
  have S0 := first_jet h h0 h2
  have S1 := Jet.mid (δ := fun i => ε i.2) (base_index m j)
    (fun _ hi => h.pos (mem_product.mp hi).2) h0 ((expect_height m j fun s => ε s^2).trans_le h2)
    (by positivity) (by positivity) fun i hi => (((Jet.self (h.first_off hi)).mul
      (row_jet (h.pos (mem_product.mp hi).2) (mem_product.mp hi).1 fun v hv =>
        h.typ _ (mem_product.mp hi).2 v hv a)).mul (Jet.self (n := bulk m) ((h.gap_off hi).trans
          (le_mul_of_one_le_left (h.pos (mem_product.mp hi).2) K1)))).mul
            (Jet.self (h.ends_off (mem_product.mp hi).1 (mem_product.mp hi).2))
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
theorem gap_mean (h : Calm a m j y a ε) {s : ℤ} (hs : s ∈ stretch m (j+1)) :
    ‖𝔼 b ∈ brick (others a) m, off (gap a m j y (glue a m j s b))‖ ≤
      ‖𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))‖ +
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
  refine conj_mean ⟨0,zero_brick⟩ _ (fun b hb => ?_) fun b hb => ?_
  · have z := slice_zero hb
    have k := h.slice_off (glue_mem hs hb) (lane_near a m)
    rw [glue_slice a m j b s z,glue_axis a m j b s z] at k
    exact k.trans (mul_le_mul_of_nonneg_right
      ((by linarith only [Nat.cast_nonneg (α := ℝ) m] : (Fintype.card Axis * m : ℝ) ≤
        Fintype.card Axis * m + m + 1).trans (bulk_path m)) p)
  · have k := h.far _ (rest_mem m j s) _ (turns_le hs) b hb
    rwa [turns_rest] at k

theorem order_other (h : Calm a m j y c ε) (hc : c ≠ a) (h0 : ε 0 ≤ ρ)
    (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    ‖𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (thins a m j y i.2 (i.1 + (k:ℤ) • unit c,c)) +
          off (way (hubs m j y) (wide m • unit c) i.1)⁻¹) -
      𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)‖ ≤
      𝔼 b ∈ brick univ m, ‖drift a m j c y (wide m ^ j • b)‖ + 12 * bulk m^2 * ρ^2 := by
  have K1 := bulk_one m
  have ho : (stretch m j).Nonempty := ⟨0,zero_stretch m j⟩
  have hb0 : (brick univ m : Finset (Axis → ℤ)).Nonempty := ⟨0,zero_brick⟩
  rw [expect_product,← expect_sub_distrib]
  refine (norm_mean _).trans ?_
  have one : ∀ b ∈ brick univ m, ‖𝔼 s ∈ stretch m j,
      (∑ k ∈ range (2*m+1), off (thins a m j y s (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹) -
      (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit c,c)) +
        off (way (hubs m j y) (wide m • unit c) b)⁻¹)‖ ≤
      ‖drift a m j c y (wide m ^ j • b)‖ + 12 * bulk m^2 * ρ^2 := fun b hb => by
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
    have p : ‖∑ k ∈ range (2*m+1),
        (𝔼 s ∈ stretch m j, off (thins a m j y s (b + (k:ℤ) • unit c,c)) -
          off (frames a m j y (b + (k:ℤ) • unit c,c)))‖ ≤ (2*m+1 : ℕ) * (8 * ρ^2) := by
      refine (norm_sum_le_of_le _ fun k hk =>
        thin_mean h hc h0 h2 (row_near hb c (mem_range.mp hk))).trans_eq ?_
      rw [sum_const,card_range,nsmul_eq_mul]
    have q := drift_near h h0 hb
    have r := mul_le_mul_of_nonneg_right (bulk_wide m) (by positivity : 0 ≤ 8 * ρ^2)
    have t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans K1) K1)
      (by positivity : 0 ≤ 8 * ρ^2)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith only [p,q,r,t]
  refine (expect_le_expect one).trans_eq ?_
  rw [expect_add_distrib,expect_const hb0]

theorem order_parts (a : Axis) (m j : ℕ) (y : Cell → Uni N) :
    𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (frames a m j y (i.1 + (k:ℤ) • unit a,a)) +
          off (gap a m j y i) + off (way (hubs m j y) (wide m • unit a) i.1)⁻¹) -
      𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit a,a)) +
        off (way (hubs m j y) (wide m • unit a) b)⁻¹) =
      𝔼 b ∈ brick univ m, ∑ k ∈ range (2*m+1), (off (frames a m j y (b + (k:ℤ) • unit a,a)) -
        off (hubs m j y (b + (k:ℤ) • unit a,a))) +
      𝔼 s ∈ stretch m (j+1), 𝔼 b ∈ brick (others a) m, off (gap a m j y (glue a m j s b)) := by
  have e1 := expect_site m j fun b =>
    ∑ k ∈ range (2*m+1), off (frames a m j y (b + (k:ℤ) • unit a,a))
  have e2 := expect_site m j fun b => off (way (hubs m j y) (wide m • unit a) b)⁻¹
  have e3 := expect_glue a m j fun i => off (gap a m j y i)
  have e4 := expect_congr (rfl : brick (univ : Finset Axis) m = _) fun b _ =>
    sum_sub_distrib (s := range (2*m+1)) (fun k : ℕ => off (frames a m j y (b + (k:ℤ) • unit a,a)))
      fun k : ℕ => off (hubs m j y (b + (k:ℤ) • unit a,a))
  rw [e3,e4,expect_add_distrib,expect_add_distrib,expect_add_distrib,e1,e2,expect_sub_distrib]
  abel

theorem order_along (h : Calm a m j y a ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    ‖𝔼 i ∈ brick univ m ×ˢ stretch m j,
        (∑ k ∈ range (2*m+1), off (frames a m j y (i.1 + (k:ℤ) • unit a,a)) +
          off (gap a m j y i) + off (way (hubs m j y) (wide m • unit a) i.1)⁻¹) -
      𝔼 b ∈ brick univ m, (∑ k ∈ range (2*m+1), off (hubs m j y (b + (k:ℤ) • unit a,a)) +
        off (way (hubs m j y) (wide m • unit a) b)⁻¹)‖ ≤
      𝔼 b ∈ brick univ m, ‖drift a m j a y (wide m ^ j • b)‖ +
        𝔼 s ∈ stretch m (j+1),
          ‖𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))‖ +
        12 * bulk m^2 * ρ^2 := by
  have K1 := bulk_one m
  have hb0 : (brick univ m : Finset (Axis → ℤ)).Nonempty := ⟨0,zero_brick⟩
  have p : ‖𝔼 b ∈ brick univ m, ∑ k ∈ range (2*m+1),
      (off (frames a m j y (b + (k:ℤ) • unit a,a)) - off (hubs m j y (b + (k:ℤ) • unit a,a)))‖ ≤
      𝔼 b ∈ brick univ m, ‖drift a m j a y (wide m ^ j • b)‖ + 4 * bulk m^2 * ρ^2 := by
    refine (norm_mean _).trans ((expect_le_expect fun b hb => drift_near h h0 hb).trans_eq ?_)
    rw [expect_add_distrib,expect_const hb0]
  have q : ‖𝔼 s ∈ stretch m (j+1), 𝔼 b ∈ brick (others a) m,
      off (gap a m j y (glue a m j s b))‖ ≤ 𝔼 s ∈ stretch m (j+1),
        ‖𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))‖ +
          (2*bulk m+1) * ρ^2 := by
    refine (norm_mean _).trans ((expect_le_expect fun s hs => gap_mean h hs).trans ?_)
    rw [expect_add_distrib,← mul_expect,expect_rest m j fun s => ε s^2]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (by linarith only [K1])) _
  have r : (2*bulk m+1) * ρ^2 ≤ 3 * bulk m^2 * ρ^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [K1]) (sq_nonneg ρ)
  have t : 0 ≤ bulk m^2 * ρ^2 := by positivity
  rw [order_parts]
  refine (norm_add_le _ _).trans ?_
  linarith only [p,q,r,t]

/-- **One level for a calm field.** -/
theorem twist_close (h : Calm a m j y c ε) (h0 : ε 0 ≤ ρ) (h2 : 𝔼 s ∈ stretch m j, ε s^2 ≤ ρ^2) :
    ‖(twist a m (j+1) c y 0 : Matrix N N ℂ) - (hub m (j+1) c y 0 : Matrix N N ℂ)‖ ≤
      𝔼 b ∈ brick univ m, ‖drift a m j c y (wide m ^ j • b)‖ +
        𝔼 s ∈ stretch m (j+1),
          ‖𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))‖ +
        1100 * bulk m^2 * ρ^2 := by
  have H := (level_hub h h0).line
  have t : 0 ≤ bulk m^2 * ρ^2 := by positivity
  have n0 : 0 ≤ 𝔼 s ∈ stretch m (j+1),
      ‖𝔼 b ∈ brick (others a) m, off (slack a m j y (s • unit a) b (wide m ^ (j+1)))‖ :=
    expect_nonneg fun _ _ => norm_nonneg _
  have key {L L' : Matrix N N ℂ} {u v : Uni N} {A B C : ℝ} (h1 : ‖off u - L‖ ≤ A)
      (h2 : ‖off v - L'‖ ≤ B) (h3 : ‖L - L'‖ ≤ C) : ‖(u : Matrix N N ℂ) - v‖ ≤ A + B + C := by
    have e : (u : Matrix N N ℂ) - v = (off u - L) - (off v - L') + (L - L') := by
      rw [← off_sub]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  rw [← dist_mul_right (comb m j y (wide m • unit c))⁻¹]
  by_cases hc : c = a
  · subst hc
    refine (key (level_along h h0 h2).line H (order_along h h0 h2)).trans ?_
    linarith only [t]
  · refine (key (level_other h hc h0 h2).line H (order_other h hc h0 h2)).trans ?_
    linarith only [t,n0]

end
end Theory.WilsonTwistStep
