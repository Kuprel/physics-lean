import math.WilsonBumpAdvance

/-!
# The effect of a changed link on the averages of all levels

One link of a field is multiplied by g or by g⁻¹. The first differences of the lines of level J are at
most θ^J ‖g - 1‖ U, where θ = B/|brick A m| and U is a product over the lower levels, which is close to
1 if the averages of the lower levels are close to flat fields. In the second difference the terms of
order ‖g - 1‖² cancel up to θ^J ‖g - 1‖² times a small factor (`change`).
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}

theorem brick_card : (brick A m).card = (2*m+1)^A.card := by
  rw [brick,Fintype.card_piFinset]
  have e (c : Axis) : (if c ∈ A then Finset.Icc (-(m:ℤ)) m else {0}).card =
      if c ∈ A then 2*m+1 else 1 := by
    split_ifs
    · rw [Int.card_Icc]
      omega
    · rfl
  simp only [e]
  rw [prod_ite_mem,univ_inter,prod_const]

theorem ratio_pos : 0 < ratio A m := by
  unfold ratio
  rw [brick_card]
  positivity

/-- With two directions a sum over links loses at least a factor 3 at each level. -/
theorem ratio_le (h : 2 ≤ A.card) : ratio A m ≤ 1 / (2*m+1) := by
  unfold ratio
  rw [brick_card]
  have b : (1:ℝ) ≤ 2*m+1 := by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have p : (2*(m:ℝ)+1)^2 ≤ (2*m+1)^A.card := pow_le_pow_right₀ b h
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [p,b]

theorem ratio_third (hm : 1 ≤ m) (h : 2 ≤ A.card) : ratio A m ≤ 1/3 := by
  refine (ratio_le h).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_)
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [this]

/-! ## The sites of the higher levels -/

/-- The site of level j to whose block p belongs. -/
def home (m : ℕ) : ℕ → (Axis → ℤ) → Axis → ℤ
  | 0,p => p
  | j+1,p => fun c => (home m j p c + m) / wide m

theorem home_zero {p : Axis → ℤ} {c : Axis} (h : p c = 0) (j : ℕ) : home m j p c = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    change (home m j p c + m) / wide m = 0
    rw [ih,zero_add]
    exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg m) (by unfold wide; omega)

theorem home_block {p : Axis → ℤ} (h : ∀ c ∉ A, p c = 0) (j : ℕ) :
    home m j p - wide m • home m (j+1) p ∈ brick A m := by
  rw [mem_brick]
  intro c
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs with hc
  · have e : home m (j+1) p c = (home m j p c + m) / wide m := rfl
    rw [e]
    have w := wide_pos m
    have a := Int.emod_nonneg (home m j p c + m) w.ne'
    have b := Int.emod_lt_of_pos (home m j p c + m) w
    have d := Int.emod_add_mul_ediv (home m j p c + m) (wide m)
    unfold wide at *
    constructor <;> omega
  · rw [home_zero (h c hc),home_zero (h c hc),mul_zero,sub_zero]

/-! ## The first level -/

section
omit [Extra]

/-- The two changes of a link. -/
theorem half_turn (g : Uni N) : ((g : Matrix N N ℂ) - 1) - (1/2 : ℝ) • ((g : Matrix N N ℂ) - (g⁻¹ : Uni N)) =
    (1/2 : ℝ) • ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1) := by
  module

theorem half_turn_inv (g : Uni N) : (((g⁻¹ : Uni N) : Matrix N N ℂ) - 1) +
    (1/2 : ℝ) • ((g : Matrix N N ℂ) - (g⁻¹ : Uni N)) =
      (1/2 : ℝ) • ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1) := by
  module

theorem uni_mul_inv (g : Uni N) : (g : Matrix N N ℂ) * ((g⁻¹ : Uni N) : Matrix N N ℂ) = 1 := by
  rw [← Submonoid.coe_mul,mul_inv_cancel,Submonoid.coe_one]

theorem uni_inv_mul (g : Uni N) : ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g : Matrix N N ℂ) = 1 := by
  rw [← Submonoid.coe_mul,inv_mul_cancel,Submonoid.coe_one]

theorem turn_square (g : Uni N) : (g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1 =
    ((g⁻¹ : Uni N) : Matrix N N ℂ) * (((g : Matrix N N ℂ) - 1) * ((g : Matrix N N ℂ) - 1)) := by
  have a := uni_inv_mul g
  have e : ((g⁻¹ : Uni N) : Matrix N N ℂ) * (((g : Matrix N N ℂ) - 1) * ((g : Matrix N N ℂ) - 1)) =
      ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g : Matrix N N ℂ) * (g : Matrix N N ℂ) -
        ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g : Matrix N N ℂ) -
        ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g : Matrix N N ℂ) + ((g⁻¹ : Uni N) : Matrix N N ℂ) := by
    noncomm_ring
  rw [e,a,one_mul,two_smul]
  abel

theorem turn_square_le (g : Uni N) : ‖(1/2 : ℝ) • ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1)‖ ≤
    ‖(g : Matrix N N ℂ) - 1‖^2 / 2 := by
  rw [norm_smul,turn_square,norm_uni_mul,Real.norm_of_nonneg (by norm_num)]
  have := norm_mul_le ((g : Matrix N N ℂ) - 1) ((g : Matrix N N ℂ) - 1)
  nlinarith only [this]

/-- The second difference of the first level. -/
theorem turn_second (g : Uni N) : (g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1 -
    ((1/2 : ℝ) • ((g : Matrix N N ℂ) - (g⁻¹ : Uni N))) * ((1/2 : ℝ) • ((g : Matrix N N ℂ) - (g⁻¹ : Uni N))) =
      -(((1/2 : ℝ) • ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1)) *
        ((1/2 : ℝ) • ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (2:ℝ) • 1))) := by
  have a := uni_inv_mul g
  have b := uni_mul_inv g
  have two : (2:ℝ) • (1 : Matrix N N ℂ) = 1 + 1 := two_smul _ _
  rw [smul_mul_smul_comm,smul_mul_smul_comm,two]
  have e1 : ((g : Matrix N N ℂ) - (g⁻¹ : Uni N)) * ((g : Matrix N N ℂ) - (g⁻¹ : Uni N)) =
      (g : Matrix N N ℂ) * g + ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g⁻¹ : Uni N) - 1 - 1 := by
    rw [sub_mul,mul_sub,mul_sub,a,b]
    abel
  have e2 : ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (1+1)) * ((g : Matrix N N ℂ) + (g⁻¹ : Uni N) - (1+1)) =
      (g : Matrix N N ℂ) * g + ((g⁻¹ : Uni N) : Matrix N N ℂ) * (g⁻¹ : Uni N) + 1 + 1 -
        (4:ℝ) • (g : Matrix N N ℂ) - (4:ℝ) • ((g⁻¹ : Uni N) : Matrix N N ℂ) + (4:ℝ) • 1 := by
    simp only [sub_mul,mul_sub,add_mul,mul_add,a,b,one_mul,mul_one]
    module
  rw [e1,e2]
  module

end

theorem trek_none {H : Type} [Group H] (x : Cell → H) {b : Axis → ℤ} (l : List Axis)
    (h : ∀ i ∈ l, b i = 0) (v : Axis → ℤ) : trek x b l v = 1 := by
  induction l generalizing v with
  | nil => rfl
  | cons c l ih =>
    rw [trek,h c (by simp),leg_zero,one_mul]
    exact ih (fun i hi => h i (List.mem_cons_of_mem c hi)) _

theorem trek_alone {H : Type} [Group H] (x : Cell → H) {b : Axis → ℤ} {c : Axis} (l : List Axis)
    (nd : l.Nodup) (hc : c ∈ l) (h : ∀ i, i ≠ c → b i = 0) (v : Axis → ℤ) :
    trek x b l v = leg x v c (b c) := by
  induction l generalizing v with
  | nil => simp at hc
  | cons i l ih =>
    obtain ⟨a,nd⟩ := List.nodup_cons.mp nd
    by_cases k : i = c
    · subst k
      rw [trek,trek_none x l (fun j hj => h j fun q => a (q ▸ hj)),mul_one]
    · rw [trek,h i k,leg_zero,one_mul,zero_smul,add_zero]
      exact ih nd ((List.mem_cons.mp hc).resolve_left fun q => k q.symm) v

theorem way_unit {H : Type} [Group H] (x : Cell → H) (v : Axis → ℤ) (c : Axis) :
    way x v (unit c) = x (v,c) := by
  rw [way,trek_alone x (c := c) _ (List.nodup_finRange _) (List.mem_finRange c)
    fun i hi => by rw [unit_apply,ite_eq_right hi],unit_apply,ite_eq_left rfl,leg_one]

/-- **The changed link in the gauge of the comb.** -/
theorem start_bump {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell} (hl : l.2 ∈ A) (hu : u l = τ l)
    (hv : v l = τ l * g) (hw : w l = τ l * g⁻¹) (ho : ∀ e, e ≠ l → v e = u e ∧ w e = u e) :
    ∃ K r, Bump A l.1 (regauge (comb τ l.1) u) (regauge (comb τ l.1) v) (regauge (comb τ l.1) w) K r
      ‖(g : Matrix N N ℂ) - 1‖ (‖(g : Matrix N N ℂ) - 1‖^2) (‖(g : Matrix N N ℂ) - 1‖^4 / 4) := by
  classical
  let t := τ l
  let g' : Uni N := t * g * t⁻¹
  have a : ‖(g' : Matrix N N ℂ) - 1‖ = ‖(g : Matrix N N ℂ) - 1‖ := norm_conj_sub_one g t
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
  refine ⟨(1/2 : ℝ) • ((g' : Matrix N N ℂ) - (g'⁻¹ : Uni N)),fun e => if e = l then 1 else 0,
    ?_,?_,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub]
    change (1/2 : ℝ) • (((g'⁻¹ : Uni N) : Matrix N N ℂ) - ((g'⁻¹⁻¹ : Uni N) : Matrix N N ℂ)) = _
    rw [inv_inv,← smul_neg,neg_sub]
  · intro e he k
    have el : e ≠ l := fun q => k (q ▸ hn)
    exact ⟨(off e el).1,(off e el).2,ite_eq_right el⟩
  · rw [sum_eq_single_of_mem l hn fun e _ he => by rw [ite_eq_right he,zero_smul,norm_zero]]
    rw [ite_eq_left rfl,one_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have x := norm_sub_le ((g' : Matrix N N ℂ) - 1) (((g'⁻¹ : Uni N) : Matrix N N ℂ) - 1)
    rw [sub_sub_sub_cancel_right,norm_inv_sub_one,a] at x
    linarith only [x]
  · rw [sum_eq_single_of_mem l hn fun e _ he => by
      rw [ite_eq_right he,(off e he).1,(off e he).2,zero_smul,sub_self,sub_zero,add_zero,norm_zero,add_zero]]
    rw [ite_eq_left rfl,one_smul,eu,ev,ew,Submonoid.coe_one,half_turn,half_turn_inv]
    have x := turn_square_le g'
    rw [a] at x
    linarith only [x]
  · rw [sum_eq_single_of_mem l hn fun e _ he => by
      rw [ite_eq_right he,(off e he).1,(off e he).2,zero_smul,mul_zero,sub_zero,two_smul,sub_self,norm_zero]]
    rw [ite_eq_left rfl,one_smul,eu,ev,ew,Submonoid.coe_one,turn_second,norm_neg]
    have x := turn_square_le g'
    rw [a] at x
    have y := (norm_mul_le _ _).trans (mul_le_mul x x (norm_nonneg _) (by positivity))
    refine y.trans_eq (by ring)

end
end Theory.WilsonBump
