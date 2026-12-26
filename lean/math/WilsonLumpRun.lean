import math.WilsonLumpBasic

/-!
# The gauge of the comb, in the normalised norms

If all links in a region are close to 1, then so are the transports (`way_level`) and the block averages
(`knit_level`). In the gauge in which the transports of τ from p along the axes are 1, the four fields are close to 1
near p, at the distance `ruffle` (`close_level`). The change from this gauge to the corresponding gauge of the next
level is nearly constant near the new site (`comb_turn`). A changed link is a `Lump` in the gauge of the comb
(`start_lump`). At the end it is shown that the numbers `ruffle`, `rests` and `seconds` are nonnegative and that they
increase with the level of the norm.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {A : Finset Axis} {m : ℕ} {q : ℕ}

/-! ## Fields which are close to 1 -/

section
variable {x : Cell → Uni N} {lo hi : Axis → ℤ} {ε : ℝ}

theorem leg_level {v : Axis → ℤ} {c : Axis} (n : ℕ)
    (h : ∀ k < n, level q ((x (v + (k:ℤ) • unit c,c) : Matrix N N ℂ) - 1) ≤ ε) :
    level q (((leg x v c n : Uni N) : Matrix N N ℂ) - 1) ≤ n * ε := by
  induction n with
  | zero => rw [Nat.cast_zero,leg_zero]; simp [level_zero]
  | succ n ih =>
    rw [Nat.cast_succ,leg_succ]
    push_cast
    rw [add_mul,one_mul]
    exact (level_mul_sub_one q _ _).trans (add_le_add (ih fun k hk => h k (by omega)) (h n (by omega)))

theorem leg_level_int {v : Axis → ℤ} {c : Axis} {n : ℤ} {M : ℕ} (hn : |n| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → level q ((x e : Matrix N N ℂ) - 1) ≤ ε) (a : lo ≤ v) (a' : v ≤ hi)
    (k : lo ≤ v + n • unit c) (k' : v + n • unit c ≤ hi) :
    level q (((leg x v c n : Uni N) : Matrix N N ℂ) - 1) ≤ M * ε := by
  have ahead (v : Axis → ℤ) (n : ℕ) (a : lo ≤ v) (k' : v + (n:ℤ) • unit c ≤ hi) (j : n ≤ M) :
      level q (((leg x v c n : Uni N) : Matrix N N ℂ) - 1) ≤ M * ε := by
    refine (leg_level n fun k hk => h _ ⟨?_,?_⟩).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j) ε0)
    · exact a.trans (le_add_of_nonneg_right (zsmul_nonneg (unit_nonneg c) (Nat.cast_nonneg k)))
    · change v + (k:ℤ) • unit c + unit c ≤ hi
      rw [add_assoc,← add_one_zsmul]
      exact step_le (by omega) k'
  rcases Int.eq_nat_or_neg n with ⟨j,rfl | rfl⟩
  · exact ahead v j a k' (by rw [Nat.abs_cast] at hn; exact_mod_cast hn)
  · rw [neg_smul,← sub_eq_add_neg] at k
    rw [leg_neg,level_inv_sub_one]
    refine ahead _ j k (by rwa [sub_add_cancel]) ?_
    rw [abs_neg,Nat.abs_cast] at hn
    exact_mod_cast hn

theorem trek_level {b : Axis → ℤ} {M : ℕ} (hb : ∀ i, |b i| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → level q ((x e : Matrix N N ℂ) - 1) ≤ ε) (l : List Axis) (nd : l.Nodup)
    {v : Axis → ℤ} (a : lo ≤ v) (a' : v ≤ hi) (k : ∀ i ∈ l, lo i ≤ v i + b i ∧ v i + b i ≤ hi i) :
    level q (((trek x b l v : Uni N) : Matrix N N ℂ) - 1) ≤ l.length * (M * ε) := by
  induction l generalizing v with
  | nil => simp [trek,level_zero]
  | cons c l ih =>
    obtain ⟨hc,nd⟩ := List.nodup_cons.mp nd
    have e (i : Axis) : (v + b c • unit c) i = if i = c then v i + b i else v i := by
      by_cases j : i = c
      · subst j; simp [unit]
      · simp [unit,j]
    have t : lo ≤ v + b c • unit c := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).1
      · exact a i
    have t' : v + b c • unit c ≤ hi := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).2
      · exact a' i
    have one := leg_level_int (hb c) ε0 h a a' t t'
    have two := ih nd t t' fun i hi => by
      rw [e,ite_eq_right (show ¬i = c from fun j => hc (j ▸ hi))]
      exact k i (List.mem_cons_of_mem c hi)
    rw [trek,List.length_cons]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have j := level_mul_sub_one q (leg x v c (b c)) (trek x b l (v + b c • unit c))
    linarith only [j,one,two]

/-- A transport in a region where all links are close to 1. -/
theorem way_level {v b : Axis → ℤ} {M : ℕ} (hb : ∀ i, |b i| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → level q ((x e : Matrix N N ℂ) - 1) ≤ ε) (a : lo ≤ v) (a' : v ≤ hi)
    (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    level q (((way x v b : Uni N) : Matrix N N ℂ) - 1) ≤ Fintype.card Axis * (M * ε) := by
  have t := trek_level hb ε0 h (List.finRange _) (List.nodup_finRange _) a a' fun i _ => ⟨k i,k' i⟩
  rw [List.length_finRange] at t
  have e : (Fintype.card Axis : ℝ) = ((Extra.D + 3 : ℕ) : ℝ) :=
    congrArg Nat.cast (Fintype.card_fin (Extra.D + 3))
  rw [e]
  exact t

/-- A block average in a region where all links are close to 1. -/
theorem knit_level (ε0 : 0 ≤ ε) {e : Cell} (h : ∀ f, Within (wide m • e.1 - rad A m)
      (wide m • (e.1 + unit e.2) + rad A m) f → level q ((x f : Matrix N N ℂ) - 1) ≤ ε) :
    level q (((knit A m x e : Uni N) : Matrix N N ℂ) - 1) ≤
      3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) := by
  have one (b : Axis → ℤ) (hb : b ∈ brick A m) : level q (((strand m x e b : Uni N) : Matrix N N ℂ) - 1) ≤
      (2 * (Fintype.card Axis * m) + (2*m+1)) * ε := by
    obtain ⟨⟨⟨a,a'⟩,k,k'⟩,⟨c,c'⟩,l,l'⟩ := strand_box (y := e.1) hb e.2
    have B := WilsonBend.brick_abs hb
    have s1 := way_level B ε0 h a a' k k'
    have s2 := way_level B ε0 h c c' l l'
    have t : wide m • e.1 + b + wide m • unit e.2 = wide m • (e.1 + unit e.2) + b := by
      rw [smul_add,add_right_comm]
    have s3 := leg_level_int (M := 2*m+1) (n := wide m) (c := e.2) (by
      rw [abs_of_pos (wide_pos m)]; simp [wide]) ε0 h k k' (by rwa [t]) (by rwa [t])
    have j := (level_mul_sub_one q (way x (wide m • e.1) b * leg x (wide m • e.1 + b) e.2 (wide m))
      (way x (wide m • (e.1 + unit e.2)) b)⁻¹).trans
        (add_le_add_left (level_mul_sub_one q _ _) _)
    rw [level_inv_sub_one] at j
    refine j.trans ?_
    push_cast at s3
    nlinarith only [s1,s2,s3]
  have o := one 0 zero_brick
  have k := level_mid_sub (s := brick A m) (o := 0) (u := strand m x e) q
  have k' : 𝔼 b ∈ brick A m, level q (((strand m x e b : Uni N) : Matrix N N ℂ) -
      ((strand m x e 0 : Uni N) : Matrix N N ℂ)) ≤ 2 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) :=
    expect_le ⟨0,zero_brick⟩ fun b hb => by
      have := level_sub q (((strand m x e b : Uni N) : Matrix N N ℂ) - 1)
        (((strand m x e 0 : Uni N) : Matrix N N ℂ) - 1)
      rw [sub_sub_sub_cancel_right] at this
      linarith only [this,one b hb,o]
  have := level_add q (((mid (brick A m) 0 (strand m x e) : Uni N) : Matrix N N ℂ) -
    ((strand m x e 0 : Uni N) : Matrix N N ℂ)) (((strand m x e 0 : Uni N) : Matrix N N ℂ) - 1)
  rw [sub_add_sub_cancel] at this
  rw [knit]
  linarith only [this,k,k',o]

end

/-! ## The distance from a flat field -/

section
variable {R : ℕ} {p : Axis → ℤ} {τ u v w : Cell → Uni N}

theorem curls_nonneg (z : Axis → ℤ) : 0 ≤ ∑ c ∈ A, ∑ c' ∈ A, curl q τ z c c' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => curl_nonneg _ _ _ _ _

theorem offs_nonneg (z : Axis → ℤ) (c : Axis) :
    0 ≤ level q ((u (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)) +
      level q ((v (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)) +
      level q ((w (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)) :=
  add_nonneg (add_nonneg (level_nonneg _ _) (level_nonneg _ _)) (level_nonneg _ _)

theorem ruffle_nonneg : 0 ≤ ruffle q A R p τ u v w :=
  sum_nonneg fun _ _ => add_nonneg (curls_nonneg _) (sum_nonneg fun _ _ => offs_nonneg _ _)

theorem ruffle_mono : Monotone fun q => ruffle q A R p τ u v w := fun _ _ h =>
  sum_le_sum fun _ _ => add_le_add (sum_le_sum fun _ _ => sum_le_sum fun _ _ => level_mono _ h)
    (sum_le_sum fun _ _ => add_le_add (add_le_add (level_mono _ h) (level_mono _ h)) (level_mono _ h))

theorem ruffle_curl {z : Axis → ℤ} (hz : z ∈ brick A R) {c c' : Axis} (hc : c ∈ A) (hc' : c' ∈ A) :
    curl q τ (p + z) c c' ≤ ruffle q A R p τ u v w := by
  have a := single_le_sum (f := fun c' => curl q τ (p + z) c c') (fun _ _ => curl_nonneg _ _ _ _ _) hc'
  have b := single_le_sum (f := fun c => ∑ c' ∈ A, curl q τ (p + z) c c')
    (fun _ _ => sum_nonneg fun _ _ => curl_nonneg _ _ _ _ _) hc
  have d := single_le_sum (f := fun z => ∑ c ∈ A, ∑ c' ∈ A, curl q τ (p + z) c c' + ∑ c ∈ A,
    (level q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
      level q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
        level q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))))
    (fun _ _ => add_nonneg (curls_nonneg _) (sum_nonneg fun _ _ => offs_nonneg _ _)) hz
  exact (a.trans b).trans ((le_add_of_nonneg_right (sum_nonneg fun _ _ => offs_nonneg _ _)).trans d)

theorem ruffle_gap {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    level q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
      level q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
        level q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) ≤ ruffle q A R p τ u v w := by
  have b := single_le_sum (f := fun c =>
    level q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
      level q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
        level q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)))
    (fun _ _ => offs_nonneg _ _) hc
  have d := single_le_sum (f := fun z => ∑ c ∈ A, ∑ c' ∈ A, curl q τ (p + z) c c' + ∑ c ∈ A,
    (level q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
      level q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) +
        level q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))))
    (fun _ _ => add_nonneg (curls_nonneg _) (sum_nonneg fun _ _ => offs_nonneg _ _)) hz
  exact b.trans ((le_add_of_nonneg_left (curls_nonneg _)).trans d)

theorem comb_near {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    level q (((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
      Fintype.card Axis * (2 * R * ruffle q A R p τ u v w) := by
  have a := Theory.WilsonBendLevel.comb_flat (q := q) (x := shift p τ) (ruffle_nonneg (q := q) (A := A) (R := R)
    (p := p) (τ := τ) (u := u) (v := v) (w := w)) (fun y hy c hc c' hc' => by
      rw [curl_shift,add_comm]
      exact ruffle_curl hy hc hc') hz hc
  have e : regauge (way (shift p τ) 0) (shift p τ) (z,c) = regauge (comb τ p) τ (p + z,c) := by
    rw [regauge_apply,regauge_apply]
    simp only [comb_shift,comb,shift]
    rw [add_comm z p,add_assoc p z (unit c)]
  rwa [e] at a

theorem gauge_gap (h : (Axis → ℤ) → Uni N) (x y : Cell → Uni N) (e : Cell) :
    level q (((regauge h x e : Uni N) : Matrix N N ℂ) - ((regauge h y e : Uni N) : Matrix N N ℂ)) =
      level q ((x e : Matrix N N ℂ) - (y e : Matrix N N ℂ)) := by
  rw [regauge_apply,regauge_apply,level_sides]

theorem gauge_bend (h : (Axis → ℤ) → Uni N) (u v w : Cell → Uni N) (e : Cell) :
    level q (((regauge h v e : Uni N) : Matrix N N ℂ) + ((regauge h w e : Uni N) : Matrix N N ℂ) -
      (2:ℝ) • ((regauge h u e : Uni N) : Matrix N N ℂ)) =
        level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ)) := by
  have k : ((regauge h v e : Uni N) : Matrix N N ℂ) + ((regauge h w e : Uni N) : Matrix N N ℂ) -
      (2:ℝ) • ((regauge h u e : Uni N) : Matrix N N ℂ) = (h e.1 : Matrix N N ℂ) *
        ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ)) *
          (((h (e.1 + unit e.2))⁻¹ : Uni N) : Matrix N N ℂ) := by
    simp only [regauge_apply,Submonoid.coe_mul,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
      Matrix.smul_mul]
  rw [k,level_mul_uni,level_uni_mul]

/-- Near p all fields are close to 1 in the gauge of the comb. -/
theorem close_level {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    level q (((regauge (comb τ p) u (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
        reach_bound R * ruffle q A R p τ u v w ∧
      level q (((regauge (comb τ p) v (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
        reach_bound R * ruffle q A R p τ u v w ∧
      level q (((regauge (comb τ p) w (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
        reach_bound R * ruffle q A R p τ u v w ∧
      level q (((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
        reach_bound R * ruffle q A R p τ u v w := by
  have a := comb_near (q := q) (p := p) (τ := τ) (u := u) (v := v) (w := w) hz hc
  have b := ruffle_gap (q := q) (p := p) (τ := τ) (u := u) (v := v) (w := w) hz hc
  have o := ruffle_nonneg (q := q) (A := A) (R := R) (p := p) (τ := τ) (u := u) (v := v) (w := w)
  have one (x : Cell → Uni N) (h : level q ((x (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)) ≤
      ruffle q A R p τ u v w) : level q (((regauge (comb τ p) x (p + z,c) : Uni N) : Matrix N N ℂ) - 1) ≤
        reach_bound R * ruffle q A R p τ u v w := by
    have t := level_tri q ((regauge (comb τ p) x (p + z,c) : Uni N) : Matrix N N ℂ)
      ((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) 1
    rw [gauge_gap] at t
    rw [reach_bound]
    linarith only [t,a,h]
  have pu := level_nonneg q ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))
  have pv := level_nonneg q ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))
  have pw := level_nonneg q ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))
  refine ⟨one u ?_,one v ?_,one w ?_,one τ ?_⟩
  · linarith only [b,pv,pw]
  · linarith only [b,pu,pw]
  · linarith only [b,pu,pv]
  · rw [sub_self,level_zero]
    exact o

end

/-! ## From the gauge of one level to the gauge of the next level -/

/-- The change from the gauge of one level to the gauge of the next level is nearly constant. -/
theorem comb_turn {τ : Cell → Uni N} {g : (Axis → ℤ) → Uni N} {p' : Axis → ℤ} {ε : ℝ}
    (ε0 : 0 ≤ ε) (h : ∀ e : Cell, e.2 ∈ A → e.1 - wide m • p' ∈ brick A (8*m+4) →
      level q (((regauge g τ e : Uni N) : Matrix N N ℂ) - 1) ≤ ε) {b : Axis → ℤ} (hb : b ∈ brick A 3) :
    level q (((comb (knit A m τ) p' (p' + b) * (g (wide m • (p' + b)))⁻¹ : Uni N) : Matrix N N ℂ) -
      ((comb (knit A m τ) p' p' * (g (wide m • p'))⁻¹ : Uni N) : Matrix N N ℂ)) ≤ drift m * ε := by
  let T := knit A m (regauge g τ)
  have small (e : Cell) (he : Within (p' - rad A 3) (p' + rad A 3) e) :
      level q ((T e : Matrix N N ℂ) - 1) ≤ 3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) :=
    knit_level ε0 fun f hf => h f (reach_three he hf).1 (reach_three he hf).2
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A 3 := rad_nonneg (by norm_num)
  have e0 : 0 ≤ 3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) := by positivity
  have w := way_level (x := T) (v := p') (b := b) (M := 3) (WilsonBend.brick_abs hb) e0 small
    (sub_le_self _ r0) (le_add_of_nonneg_right r0)
    (by rw [sub_eq_add_neg]; exact add_le_add_right b1 _) (add_le_add_right b2 _)
  have t : T = regauge (fun y => g (wide m • y)) (knit A m τ) := knit_regauge A m τ g
  rw [t,way_regauge] at w
  have e1 : comb (knit A m τ) p' (p' + b) = way (knit A m τ) p' b := by
    rw [comb,add_sub_cancel_left]
  have e2 : comb (knit A m τ) p' p' = 1 := by rw [comb,sub_self,way_zero]
  rw [e1,e2,one_mul]
  have j := level_left q (way (knit A m τ) p' b * (g (wide m • (p' + b)))⁻¹) (g (wide m • p'))⁻¹ (g (wide m • p'))
  rw [mul_inv_cancel,← mul_assoc,Submonoid.coe_one] at j
  rw [← j]
  refine w.trans_eq ?_
  unfold drift
  push_cast
  ring

/-! ## The first level -/

section
omit [Extra]

theorem turn_square_level (g : Uni N) :
    level q ((1/2 : ℝ) • ((g : Matrix N N ℂ) + ((g⁻¹ : Uni N) : Matrix N N ℂ) - (2:ℝ) • 1)) ≤
      level (q+1) ((g : Matrix N N ℂ) - 1)^2 / 2 := by
  have a := level_smul q ((g : Matrix N N ℂ) + ((g⁻¹ : Uni N) : Matrix N N ℂ) - (2:ℝ) • 1) (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at a
  have b := level_mul q ((g : Matrix N N ℂ) - 1) ((g : Matrix N N ℂ) - 1)
  rw [← level_uni_mul q g⁻¹,← turn_square] at b
  linarith only [a,b]

end

/-- **The changed link in the gauge of the comb.** -/
theorem start_lump {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell} (hl : l.2 ∈ A) (hu : u l = τ l)
    (hv : v l = τ l * g) (hw : w l = τ l * g⁻¹) (ho : ∀ e, e ≠ l → v e = u e ∧ w e = u e) :
    ∃ K r, Lump A l.1 (regauge (comb τ l.1) u) (regauge (comb τ l.1) v) (regauge (comb τ l.1) w) K r
      (fun q => level q ((g : Matrix N N ℂ) - 1)) (fun q => level (q+1) ((g : Matrix N N ℂ) - 1)^2)
        fun q => level (q+2) ((g : Matrix N N ℂ) - 1)^4 := by
  classical
  let t := τ l
  let g' : Uni N := t * g * t⁻¹
  have a (q : ℕ) : level q ((g' : Matrix N N ℂ) - 1) = level q ((g : Matrix N N ℂ) - 1) := level_conj_sub_one q g t
  have inv : t * g⁻¹ * t⁻¹ = g'⁻¹ := by simp only [g']; group
  have c0 : comb τ l.1 l.1 = 1 := by rw [comb,sub_self,way_zero]
  have c1 : comb τ l.1 (l.1 + unit l.2) = t := by
    rw [comb,add_sub_cancel_left,way_unit]
  have eu : regauge (comb τ l.1) u l = 1 := by
    rw [regauge_apply,c0,c1,hu,one_mul,mul_inv_cancel]
  have ev : regauge (comb τ l.1) v l = g' := by rw [regauge_apply,c0,c1,hv,one_mul]
  have ew : regauge (comb τ l.1) w l = g'⁻¹ := by rw [regauge_apply,c0,c1,hw,one_mul,inv]
  have hn : l ∈ near A l.1 := mem_near.mpr ⟨by rw [sub_self]; exact zero_brick,hl⟩
  have off (e : Cell) (he : e ≠ l) : regauge (comb τ l.1) v e = regauge (comb τ l.1) u e ∧
      regauge (comb τ l.1) w e = regauge (comb τ l.1) u e := by
    simp only [regauge_apply,(ho e he).1,(ho e he).2,and_self]
  refine ⟨(1/2 : ℝ) • ((g' : Matrix N N ℂ) - ((g'⁻¹ : Uni N) : Matrix N N ℂ)),fun e => if e = l then 1 else 0,
    ?_,?_,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub]
    change (1/2 : ℝ) • (((g'⁻¹ : Uni N) : Matrix N N ℂ) - ((g'⁻¹⁻¹ : Uni N) : Matrix N N ℂ)) = _
    rw [inv_inv,← smul_neg,neg_sub]
  · intro e he k
    have el : e ≠ l := fun j => k (j ▸ hn)
    exact ⟨(off e el).1,(off e el).2,ite_eq_right el⟩
  · intro q
    rw [sum_eq_single_of_mem l hn fun e _ he => by rw [ite_eq_right he,abs_zero,zero_mul]]
    rw [ite_eq_left rfl,abs_one,one_mul]
    have y := level_smul q ((g' : Matrix N N ℂ) - ((g'⁻¹ : Uni N) : Matrix N N ℂ)) (1/2)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at y
    have x := level_sub q ((g' : Matrix N N ℂ) - 1) (((g'⁻¹ : Uni N) : Matrix N N ℂ) - 1)
    rw [sub_sub_sub_cancel_right,level_inv_sub_one,a] at x
    linarith only [x,y]
  · intro q
    rw [sum_eq_single_of_mem l hn fun e _ he => by
      rw [ite_eq_right he,(off e he).1,(off e he).2,zero_smul,sub_self,sub_zero,add_zero,level_zero,add_zero]]
    rw [ite_eq_left rfl,one_smul,eu,ev,ew,Submonoid.coe_one,half_turn,half_turn_inv]
    have x := turn_square_level (q := q) g'
    rw [a] at x
    linarith only [x]
  · intro q
    rw [sum_eq_single_of_mem l hn fun e _ he => by
      rw [ite_eq_right he,(off e he).1,(off e he).2,zero_smul,mul_zero,sub_zero,two_smul,sub_self,level_zero]]
    rw [ite_eq_left rfl,one_smul,eu,ev,ew,Submonoid.coe_one,turn_second,level_neg]
    have x := turn_square_level (q := q+1) g'
    rw [a] at x
    have y := level_mul_le _ _ x x
    have z : 0 ≤ level (q+2) ((g : Matrix N N ℂ) - 1)^4 := pow_nonneg (level_nonneg _ _) 4
    linarith only [y,z]

/-! ## The recursion for the errors -/

section
omit [Extra]
variable {θ C : ℝ} {a : ℕ → ℝ} {ζ : ℕ → ℕ → ℝ}

theorem rests_nonneg (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (a0 : ∀ q, 0 ≤ a q) (ζ0 : ∀ i q, 0 ≤ ζ i q) (j q : ℕ) :
    0 ≤ rests θ C a ζ j q := by
  induction j generalizing q with
  | zero => exact sq_nonneg _
  | succ j ih =>
    have x := ih q
    have y := ih (q+1)
    have z := ζ0 j (q+1)
    have t := a0 (q+1)
    rw [rests]
    positivity

theorem seconds_nonneg (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (a0 : ∀ q, 0 ≤ a q) (ζ0 : ∀ i q, 0 ≤ ζ i q) (j q : ℕ) :
    0 ≤ seconds θ C a ζ j q := by
  induction j generalizing q with
  | zero => exact pow_nonneg (a0 _) 4
  | succ j ih =>
    have x := ih q
    have y := ih (q+1)
    have z := ζ0 j (q+1)
    have z' := ζ0 j (q+2)
    have t := a0 (q+1)
    have r := rests_nonneg θ0 C0 a0 ζ0 j (q+1)
    rw [seconds]
    positivity

theorem rests_mono (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (a0 : ∀ q, 0 ≤ a q) (ζ0 : ∀ i q, 0 ≤ ζ i q) (ha : Monotone a)
    (hζ : ∀ i, Monotone (ζ i)) (j : ℕ) : Monotone (rests θ C a ζ j) := by
  induction j with
  | zero => exact fun q q' h => pow_le_pow_left₀ (a0 _) (ha (by omega)) 2
  | succ j ih =>
    intro q q' h
    have h1 : q+1 ≤ q'+1 := by omega
    have r := rests_nonneg θ0 C0 a0 ζ0 j (q+1)
    have t := a0 (q+1)
    have z := ζ0 j (q'+1)
    rw [rests,rests]
    have b := ih h
    have b1 := ih h1
    have d := ha h1
    have e := hζ j h1
    gcongr

theorem seconds_mono (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (a0 : ∀ q, 0 ≤ a q) (ζ0 : ∀ i q, 0 ≤ ζ i q) (ha : Monotone a)
    (hζ : ∀ i, Monotone (ζ i)) (j : ℕ) : Monotone (seconds θ C a ζ j) := by
  induction j with
  | zero => exact fun q q' h => pow_le_pow_left₀ (a0 _) (ha (by omega)) 4
  | succ j ih =>
    intro q q' h
    have h1 : q+1 ≤ q'+1 := by omega
    have h2 : q+2 ≤ q'+2 := by omega
    have r1 := rests_nonneg θ0 C0 a0 ζ0 j (q+1)
    have r2 := rests_nonneg θ0 C0 a0 ζ0 j (q+2)
    have r1' := rests_nonneg θ0 C0 a0 ζ0 j (q'+1)
    have s1 := seconds_nonneg θ0 C0 a0 ζ0 j (q+1)
    have t1 := a0 (q+1)
    have t2 := a0 (q+2)
    have t1' := a0 (q'+1)
    have z1 := ζ0 j (q'+1)
    have z2 := ζ0 j (q'+2)
    rw [seconds,seconds]
    have b := ih h
    have b1 := ih h1
    have m1 := rests_mono θ0 C0 a0 ζ0 ha hζ j h1
    have m2 := rests_mono θ0 C0 a0 ζ0 ha hζ j h2
    have d1 := ha h1
    have d2 := ha h2
    have e1 := hζ j h1
    have e2 := hζ j h2
    gcongr

end

end
end Theory.WilsonLump
