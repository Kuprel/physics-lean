import math.WilsonTwistD

/-!
# A field which is calm near the origin

A step s along the axis at the level j+1 is a number of blocks of the level j and a rest. So the
average over s and over a slice is the average over the sites of a block and over the rests
(`expect_glue`). `Calm a m j y c ε` says that in the gauges of the module before all lines near the
site 0 are close to 1, with a bound ε which may depend on the height over the sites of level j. Then
also the paths, the straight lines and the defects in the formulas for the level j+1 are close to 1.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend
open Theory.WilsonSlack Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## Steps along the axis -/

theorem brick_univ {r : ℕ} {v : Axis → ℤ} : v ∈ brick univ r ↔ ∀ i, -(r:ℤ) ≤ v i ∧ v i ≤ r := by
  simp [mem_brick]

section
variable {a : Axis} {m j : ℕ} {s t : ℤ} {b : Axis → ℤ} {i : (Axis → ℤ) × ℤ}

omit [Extra] in
theorem rest_mem (m j : ℕ) (s : ℤ) : rest m j s ∈ Finset.Icc (-span m j) (span m j) := by
  have p := pow_pos (wide_pos m) j
  have e := span_eq m j
  have q := Int.emod_nonneg (s + span m j) p.ne'
  have r := Int.emod_lt_of_pos (s + span m j) p
  rw [Finset.mem_Icc]
  unfold rest
  omega

omit [Extra] in
theorem step_parts (h : s ∈ Finset.Icc (-span m j) (span m j)) :
    turns m j (wide m ^ j * t + s) = t ∧ rest m j (wide m ^ j * t + s) = s := by
  have p := pow_pos (wide_pos m) j
  have e := span_eq m j
  rw [Finset.mem_Icc] at h
  have f : wide m ^ j * t + s + span m j = s + span m j + wide m ^ j * t := by ring
  unfold turns rest
  rw [f,Int.add_mul_ediv_left _ _ p.ne',Int.add_mul_emod_self_left,
    Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
  constructor <;> ring

omit [Extra] in
theorem rest_zero (m j : ℕ) : rest m j 0 = 0 := by
  have h := (step_parts (m := m) (j := j) (s := 0) (t := 0) (Finset.mem_Icc.mpr (by
    have := span_nonneg m j
    omega))).2
  rwa [mul_zero,add_zero] at h

omit [Extra] in
theorem turns_le (h : s ∈ stretch m (j+1)) : |turns m j s| ≤ m := by
  have p := pow_pos (wide_pos m) j
  have e := span_eq m j
  have S : span m (j+1) = span m j + wide m ^ j * m := rfl
  have r := turns_rest m j s
  have q := Finset.mem_Icc.mp (rest_mem m j s)
  rw [mem_stretch,S] at h
  rw [abs_le]
  constructor
  · by_contra k
    have k' : turns m j s ≤ -m - 1 := by omega
    have w := mul_le_mul_of_nonneg_left k' p.le
    nlinarith only [w,r,q.2,h.1,e]
  · by_contra k
    have k' : (m:ℤ) + 1 ≤ turns m j s := by omega
    have w := mul_le_mul_of_nonneg_left k' p.le
    nlinarith only [w,r,q.1,h.2,e]

theorem slice_zero (hb : b ∈ brick (others a) m) : b a = 0 := by
  have k := mem_brick.mp hb a
  rwa [ite_eq_right (by simp [mem_others])] at k

theorem glue_mem (hs : s ∈ stretch m (j+1)) (hb : b ∈ brick (others a) m) :
    glue a m j s b ∈ brick univ m ×ˢ stretch m j := by
  refine mem_product.mpr ⟨brick_univ.mpr fun k => ?_,rest_mem m j s⟩
  have t := abs_le.mp (turns_le hs)
  have q := abs_le.mp (brick_abs hb k)
  have z := slice_zero hb
  change -(m:ℤ) ≤ (turns m j s • unit a + b) k ∧ (turns m j s • unit a + b) k ≤ m
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_at]
  split_ifs with h
  · subst h
    omega
  · omega

theorem step_mem (hi : i ∈ brick univ m ×ˢ stretch m j) :
    wide m ^ j * i.1 a + i.2 ∈ stretch m (j+1) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have q := brick_scale h1 j a
  have S : span m (j+1) = span m j + wide m ^ j * m := rfl
  rw [mem_stretch] at h2 ⊢
  omega

theorem glue_of (hi : i ∈ brick univ m ×ˢ stretch m j) :
    glue a m j (wide m ^ j * i.1 a + i.2) (Function.update i.1 a 0) = i := by
  obtain ⟨e1,e2⟩ := step_parts (t := i.1 a) (mem_product.mp hi).2
  rw [glue,e1,e2,update_add]

/-- **The average over the steps and over a slice** is the average over the sites of a block and
over the rests. -/
theorem expect_glue {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (a : Axis) (m j : ℕ)
    (f : (Axis → ℤ) × ℤ → E) :
    𝔼 s ∈ stretch m (j+1), 𝔼 b ∈ brick (others a) m, f (glue a m j s b) =
      𝔼 i ∈ brick univ m ×ˢ stretch m j, f i := by
  rw [← expect_product' (stretch m (j+1)) (brick (others a) m) fun s b => f (glue a m j s b)]
  refine expect_nbij' (fun q => glue a m j q.1 q.2)
    (fun i => (wide m ^ j * i.1 a + i.2,Function.update i.1 a 0)) (fun q hq => ?_) (fun i hi => ?_)
    (fun q hq => ?_) (fun i hi => glue_of hi) fun _ _ => rfl
  · exact glue_mem (mem_product.mp hq).1 (mem_product.mp hq).2
  · exact mem_product.mpr ⟨step_mem hi,update_brick (mem_product.mp hi).1 a⟩
  · have z := slice_zero (mem_product.mp hq).2
    exact Prod.ext (glue_step a m j q.2 q.1 z) (glue_slice a m j q.2 q.1 z)

theorem expect_height {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (m j : ℕ) (g : ℤ → E) :
    𝔼 i ∈ (brick univ m : Finset (Axis → ℤ)) ×ˢ stretch m j, g i.2 = 𝔼 s ∈ stretch m j, g s := by
  rw [expect_product' (brick univ m) (stretch m j) fun _ s => g s]
  exact expect_const ⟨0,zero_brick⟩ _

theorem expect_site {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (m j : ℕ) (g : (Axis → ℤ) → E) :
    𝔼 i ∈ (brick univ m : Finset (Axis → ℤ)) ×ˢ stretch m j, g i.1 = 𝔼 b ∈ brick univ m, g b := by
  rw [expect_product' (brick univ m) (stretch m j) fun b _ => g b]
  exact expect_congr rfl fun b _ => expect_const ⟨0,zero_stretch m j⟩ _

theorem expect_rest {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (m j : ℕ) (g : ℤ → E) :
    𝔼 s ∈ stretch m (j+1), g (rest m j s) = 𝔼 s ∈ stretch m j, g s := by
  have e := expect_glue (0 : Axis) m j fun i => g i.2
  rw [expect_height] at e
  rw [← e]
  exact expect_congr rfl fun s _ => (expect_const ⟨0,zero_brick⟩ _).symm

end

/-! ## Calm fields -/

/-- In the gauges `comb`, `base` and `lift` all lines near the site 0 are close to 1. -/
structure Calm (a : Axis) (m j : ℕ) (y : Cell → Uni N) (c : Axis) (ε : ℤ → ℝ) : Prop where
  sym : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, ‖off (hubs m j y (v,c))‖ ≤ ε s
  typ : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, ‖off (frames a m j y (v,c))‖ ≤ ε s
  thin : ∀ s ∈ stretch m j, ∀ v ∈ brick univ (3*m+1), ∀ c, c ≠ a →
    ‖off (thins a m j y s (v,c))‖ ≤ ε s
  first : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m →
    ‖off (slack a m j y 0 0 (wide m ^ j * t + s))‖ ≤ ε s
  last : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m →
    ‖off (slack a m j y (wide m ^ j • wide m • unit c) 0 (wide m ^ j * t + s))‖ ≤ ε s
  far : ∀ s ∈ stretch m j, ∀ t : ℤ, |t| ≤ m → ∀ b ∈ brick (others a) m,
    ‖off (slack a m j y ((wide m ^ j * t + s) • unit a) b (wide m ^ (j+1)))‖ ≤ ε s

/-- A bound for the number of lines in the paths below. -/
def bulk (m : ℕ) : ℝ := Fintype.card Axis * m + 3*m + 2

theorem bulk_path (m : ℕ) : Fintype.card Axis * m + m + 1 ≤ bulk m := by
  unfold bulk
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem bulk_wide (m : ℕ) : ((2*m+1 : ℕ) : ℝ) ≤ bulk m := by
  have h : (0:ℝ) ≤ Fintype.card Axis * m := by positivity
  unfold bulk
  push_cast
  linarith only [h,Nat.cast_nonneg (α := ℝ) m]

theorem bulk_one (m : ℕ) : 1 ≤ bulk m := by
  have h : (0:ℝ) ≤ Fintype.card Axis * m := by positivity
  unfold bulk
  linarith only [h,Nat.cast_nonneg (α := ℝ) m]

omit [Extra] in
theorem wide_cast (m : ℕ) : ((2*m+1 : ℕ) : ℤ) = wide m := by simp [wide]

section
variable {a c : Axis} {m j : ℕ} {y : Cell → Uni N} {ε : ℤ → ℝ} {s : ℤ} {b : Axis → ℤ}
  {i : (Axis → ℤ) × ℤ}

theorem Calm.pos (h : Calm a m j y c ε) (hs : s ∈ stretch m j) : 0 ≤ ε s :=
  (norm_nonneg _).trans (h.sym s hs 0 zero_brick a)

theorem slice_near (hb : b ∈ brick univ m) {v : Axis → ℤ} (hv : v ∈ brick univ (2*m+1)) :
    v + b ∈ brick univ (3*m+1) ∧ v + b a • unit a ∈ brick univ (3*m+1) ∧
      v ∈ brick univ (3*m+1) := by
  rw [brick_univ] at hb hv
  refine ⟨brick_univ.mpr fun k => ?_,brick_univ.mpr fun k => ?_,brick_univ.mpr fun k => ?_⟩ <;>
  · have := hb k
    have := hb a
    have := hv k
    (try simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_at])
    (try split_ifs) <;> push_cast at * <;> omega

theorem lane_near (c : Axis) (m : ℕ) : wide m • unit c ∈ brick univ (2*m+1) := by
  refine brick_univ.mpr fun k => ?_
  simp only [Pi.smul_apply,smul_eq_mul,unit_at,wide]
  split_ifs <;> push_cast <;> omega

theorem row_near (hb : b ∈ brick univ m) (c : Axis) {k : ℕ} (hk : k < 2*m+1) :
    b + (k:ℤ) • unit c ∈ brick univ (3*m+1) := by
  rw [brick_univ] at hb
  refine brick_univ.mpr fun n => ?_
  have := hb n
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_at]
  split_ifs <;> push_cast <;> omega

/-- A path in the slice at the height i₂. -/
theorem Calm.slice_off (h : Calm a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) {v : Axis → ℤ}
    (hv : v ∈ brick univ (2*m+1)) :
    ‖off (way (thins a m j y i.2) (v + i.1 a • unit a) (Function.update i.1 a 0))‖ ≤
      Fintype.card Axis * m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨n1,n2,_⟩ := slice_near (a := a) h1 hv
  have e : v + i.1 a • unit a + Function.update i.1 a 0 = v + i.1 := by rw [add_assoc,update_add]
  rw [mul_assoc]
  refine way_off (h.pos h2) (fun k => ?_) (fun w hw c' hc' => h.thin _ h2 w hw c' fun k => ?_) n2
    (by rwa [e])
  · exact brick_abs (update_brick h1 a) k
  · subst k
    simp at hc'

theorem Calm.road_off (h : Calm a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) {v : Axis → ℤ}
    (hv : v ∈ brick univ (2*m+1))
    (hs : ‖off (slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2))‖ ≤ ε i.2) :
    ‖off (path a m j y v i)‖ ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨_,n2,n3⟩ := slice_near (a := a) h1 hv
  have p := h.pos h2
  have a1 : ‖off (leg (frames a m j y) v a (i.1 a))‖ ≤ |((i.1 a : ℤ) : ℝ)| * ε i.2 :=
    leg_off _ fun t t0 t1 => h.typ _ h2 _ (brick_mid n3 (mem_univ a) (by
      have q := brick_abs n2 a
      simpa [unit] using q) t0 t1.le) a
  have a2 : |((i.1 a : ℤ) : ℝ)| * ε i.2 ≤ m * ε i.2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast brick_abs h1 a) p
  have a3 := h.slice_off hi hv
  have a4 := mul_le_mul_of_nonneg_right (bulk_path m) p
  have a5 : ‖off (lift a m j y i.2 (v + i.1 a • unit a) *
      (slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2))⁻¹ *
        (lift a m j y i.2 (v + i.1 a • unit a))⁻¹)‖ ≤ ε i.2 := by
    rw [norm_off_conj,norm_off_inv]
    exact hs
  rw [path_split]
  refine (norm_off_mul _ _).trans ((add_le_add (norm_off_mul _ _) a3).trans ?_)
  linarith only [a1,a2,a4,a5]

theorem Calm.first_off (h : Calm a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    ‖off (path a m j y 0 i)‖ ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  refine h.road_off hi zero_brick ?_
  rw [smul_zero]
  exact h.first _ h2 _ (brick_abs h1 a)

theorem Calm.last_off (h : Calm a m j y c ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    ‖off (path a m j y (wide m • unit c) i)‖ ≤ bulk m * ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  exact h.road_off hi (lane_near c m) (h.last _ h2 _ (brick_abs h1 a))

/-- The path of symmetric lines at the end of the line of level j+1. -/
theorem Calm.ends_off (h : Calm a m j y c ε) (hb : b ∈ brick univ m) (hs : s ∈ stretch m j) :
    ‖off (way (hubs m j y) (wide m • unit c) b)⁻¹‖ ≤ bulk m * ε s := by
  obtain ⟨n1,_,n3⟩ := slice_near (a := a) hb (lane_near c m)
  have p := h.pos hs
  rw [norm_off_inv]
  refine (way_off p (fun k => brick_abs hb k) (fun w hw c' _ => h.sym _ hs w hw c') n3 n1).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by linarith only [Nat.cast_nonneg (α := ℝ) m] :
    (Fintype.card Axis * m : ℝ) ≤ Fintype.card Axis * m + m + 1).trans (bulk_path m)) p

/-- A straight line of lines close to 1. -/
theorem row_jet {z : Cell → Uni N} {δ : ℝ} (δ0 : 0 ≤ δ) (hb : b ∈ brick univ m)
    (h : ∀ v ∈ brick univ (3*m+1), ‖off (z (v,c))‖ ≤ δ) :
    Jet (bulk m) (bulk m^2) δ (leg z b c (wide m))
      (∑ k ∈ range (2*m+1), off (z (b + (k:ℤ) • unit c,c))) := by
  have a := leg_jet (z := z) (v := b) (c := c) δ0 (2*m+1) fun k hk => h _ (row_near hb c hk)
  rw [wide_cast] at a
  exact a.mono δ0 (bulk_wide m) (pow_le_pow_left₀ (Nat.cast_nonneg _) (bulk_wide m) 2)

theorem Calm.gap_off (h : Calm a m j y a ε) (hi : i ∈ brick univ m ×ˢ stretch m j) :
    ‖off (gap a m j y i)‖ ≤ ε i.2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have e (u w : Uni N) : ‖off (w⁻¹ * u * w)‖ = ‖off u‖ := by
    have k := norm_off_conj u w⁻¹
    rwa [inv_inv] at k
  rw [gap,e,norm_off_conj,norm_off_inv]
  exact h.far _ h2 _ (brick_abs h1 a) _ (update_brick h1 a)

end

end
end Theory.WilsonTwistStep
