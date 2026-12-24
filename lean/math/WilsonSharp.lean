import math.WilsonBreadth
import math.WilsonPerimeter

/-!
# The string tension at weak coupling decreases at least as fast as the power d - 1 of the coupling

Let P be any infinite-volume limit of the Wilson theory on ℤ^d with a compact gauge group and a
unitary representation of dimension N, with weight exp(-β ∑ (1 - Re tr ρ(plaquette)/N)). Put
l = N²/β and let l ≤ 1/4. The dimension is d = `Extra.D` + 3.

* For d ≥ 4 the string tension is at most C l^(d-1) (`Limit.tension_dim`). For d = 4 it is at most
  7·10²¹ l³ (`Limit.tension_cube`).
* For d ≥ 3 the string tension is at most C l^(d-1) log(1/l)^(d-2) (`Limit.tension_dim_log`). For
  d = 3 it is at most 5·10¹¹ l² log(1/l) (`Limit.tension_plane`).

The constants depend only on the dimension. The width of the box in `Limit.tension_width` is chosen
as large as the bounds for the loops allow. This is 1/l up to a constant for d ≥ 4. For d = 3 a
logarithm is lost.
-/

set_option autoImplicit false

namespace Theory.WilsonSharp
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonLoom Theory.WilsonPerimeter
noncomputable section

/-! ## The choice of the width -/

theorem widest {c : ℝ} (c0 : 0 < c) (h : 4*c ≤ 1) :
    ∃ w : ℕ, 1 ≤ w ∧ c*(w+1) ≤ 1 ∧ 1/(w:ℝ) ≤ 2*c := by
  have k : 4 ≤ 1/c := (le_div_iff₀ c0).mpr h
  have a := Nat.floor_le (show 0 ≤ 1/c by positivity)
  have b := Nat.lt_floor_add_one (1/c)
  have e : (4:ℕ) ≤ ⌊1/c⌋₊ := Nat.le_floor (by exact_mod_cast k)
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ⌊1/c⌋₊ by omega)
  rw [hw] at a b e
  push_cast at a b
  have w1 : 1 ≤ w := by omega
  have w0 : (0:ℝ) < w := Nat.cast_pos.mpr w1
  refine ⟨w,w1,?_,?_⟩
  · rwa [le_div_iff₀ c0,mul_comm] at a
  rw [div_le_iff₀ w0]
  have p : 1/c * c = 1 := div_mul_cancel₀ _ c0.ne'
  have q : 1/c/2 ≤ w := by linarith only [b,k]
  have := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*c by positivity)
  calc (1:ℝ) = 2*c*(1/c/2) := by field_simp
    _ ≤ _ := this

theorem log_two_gt : (69:ℝ)/100 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

/-- The width with a logarithm. -/
theorem widest_log {a l : ℝ} (l0 : 0 < l) (hl : l ≤ a) (h : 4*a ≤ 1) : ∃ j : ℕ, 1 ≤ j ∧
    a*(1+j)*2^j ≤ 1 ∧ 1/((2:ℝ)^j - 1) ≤ 18*a*Real.log (1/l) := by
  have a0 : 0 < a := l0.trans_le hl
  have low (j : ℕ) (k : a*(1+j)*2^j ≤ 1) : (j:ℝ) * Real.log 2 ≤ Real.log (1/l) := by
    have p : (0:ℝ) < 2^j := by positivity
    have q : (2:ℝ)^j ≤ 1/l := by
      rw [le_div_iff₀ l0]
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have u : l ≤ a*(1+j) := by nlinarith only [hl,mul_nonneg a0.le j0]
      have := mul_le_mul_of_nonneg_right u p.le
      linarith only [this,k]
    have := Real.log_le_log p q
    rwa [Real.log_pow] at this
  let S := {j : ℕ | a*(1+j)*2^j ≤ 1}
  have s1 : (1:ℕ) ∈ S := by
    change a*(1+((1:ℕ):ℝ))*2^1 ≤ 1
    norm_num
    linarith only [h]
  have t := log_two_gt
  have bd : ∀ j ∈ S, j ≤ ⌈Real.log (1/l)/Real.log 2⌉₊ := fun j k => by
    have := low j k
    rw [← le_div_iff₀ (by linarith only [t])] at this
    exact_mod_cast this.trans (Nat.le_ceil _)
  have fin : BddAbove S := ⟨_,bd⟩
  let j := sSup S
  have hj : j ∈ S := Nat.sSup_mem ⟨1,s1⟩ fin
  have j1 : 1 ≤ j := le_csSup fin s1
  have nj : ¬ a*(1+((j+1:ℕ):ℝ))*2^(j+1) ≤ 1 := fun k => by
    have := le_csSup fin (show j+1 ∈ S from k)
    omega
  refine ⟨j,j1,hj,?_⟩
  have g := low j hj
  have jr : (1:ℝ) ≤ j := Nat.one_le_cast.mpr j1
  have p1 : (2:ℝ)^j = 2 * 2^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel j1]
  have p2 : (1:ℝ) ≤ 2^(j-1) := one_le_pow₀ one_le_two
  have P0 : (0:ℝ) < 2^j - 1 := by linarith only [p1,p2]
  rw [div_le_iff₀ P0]
  have q := (not_le.mp nj).le
  push_cast at q
  rw [pow_succ] at q
  have j3 : 1+((j:ℝ)+1) ≤ 3*j := by linarith only [jr]
  have half : (2:ℝ)^j ≤ 2*(2^j - 1) := by linarith only [p1,p2]
  have g' : 3*(j:ℝ) ≤ 9/2 * Real.log (1/l) := by
    have := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ j by linarith only [jr])
    linarith only [this,g]
  have L0 : 0 ≤ Real.log (1/l) := by linarith only [g',jr]
  calc 1 ≤ a*(1+((j:ℝ)+1))*(2^j*2) := q
    _ ≤ a*(9/2 * Real.log (1/l))*(2*(2^j-1)*2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (j3.trans g') a0.le) ?_ (by positivity)
        (by positivity)
      linarith only [half]
    _ = _ := by ring

/-! ## The bounds -/

section
variable [Extra]

theorem rects_ge : 2*(Extra.D+1) ≤ rects := Nat.le_add_right _ _

/-- The constant for one rectangle. -/
def ratio : ℝ := 4*(2*(rects : ℕ)+1)^2

theorem rects_two : 2*rects = (Extra.D+1)*(Extra.D+4) := by
  have g := Finset.sum_range_reflect (fun j => j) (Extra.D+1)
  have k := Finset.sum_range_id_mul_two (Extra.D+1)
  have e : ∑ j ∈ Finset.range (Extra.D+1), (Extra.D - j) = ∑ j ∈ Finset.range (Extra.D+1), j := by
    rw [← g]
    exact Finset.sum_congr rfl fun j _ => by omega
  rw [rects,e]
  rw [Nat.add_sub_cancel] at k
  linarith only [k]

theorem ratio_eq : ratio = 4*((Extra.D:ℝ)^2+5*Extra.D+5)^2 := by
  have k : 2*((rects : ℕ) : ℝ) = ((Extra.D:ℝ)+1)*(Extra.D+4) := by exact_mod_cast rects_two
  rw [ratio,k]
  ring

theorem ratio_ge : 25 * ((Extra.D:ℝ)+2) ≤ ratio := by
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r : 2*((Extra.D:ℝ)+1) ≤ (rects : ℕ) := by exact_mod_cast rects_ge
  rw [ratio]
  nlinarith only [d0,r]

variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The bound of a box with a bound for the inverse of its width. -/
theorem box_bound (h : Limit R ν β P) (hb : 0 < β) {w : ℕ} (hw : 1 ≤ w) {C x : ℝ} (hC : 10 ≤ C)
    (s : ratio * C * ((Fintype.card N : ℝ)^2/β) * (w+1) ≤ 1)
    (g : lack R P (w+1) (w+1) ≤ C * ((Fintype.card N : ℝ)^2/β) * (w+1)) (hx : 1/(w:ℝ) ≤ x) :
    tension R P ≤ 10 * (Extra.D+2) * ((Fintype.card N : ℝ)^2/β) * x^(Extra.D+1) := by
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have w0 : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have r0 : 0 < ratio := lt_of_lt_of_le (by positivity) r1
  have a := h.tension_width hb hw (by
    refine le_trans ?_ s
    have : 250 * ((Extra.D:ℝ)+2) ≤ ratio * C := by
      have := mul_le_mul_of_nonneg_left hC r0.le
      linarith only [this,r1]
    have := mul_le_mul_of_nonneg_right this (mul_pos l0 (by linarith only [w0] : (0:ℝ) < w+1)).le
    linarith only [this]) (by
    have := mul_le_mul_of_nonneg_left g r0.le
    change ratio * _ ≤ 1
    linarith only [this,s])
  refine a.trans ?_
  have e : (1/(w:ℝ))^(Extra.D+1) ≤ x^(Extra.D+1) := pow_le_pow_left₀ (by positivity) hx _
  have k := mul_le_mul_of_nonneg_left e
    (show 0 ≤ 10 * ((Extra.D:ℝ)+2) * ((Fintype.card N : ℝ)^2/β) by positivity)
  refine le_of_eq_of_le ?_ k
  rw [one_div,inv_pow,div_eq_mul_inv]

/-- The trivial region. -/
theorem box_first (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    tension R P ≤ 10 * (Extra.D+2) * ((Fintype.card N : ℝ)^2/β) * x^(Extra.D+1) := by
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have a := first h hb small
  have e := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := Extra.D+1) hx)
    (show 0 ≤ 10 * ((Extra.D:ℝ)+2) * ((Fintype.card N : ℝ)^2/β) by positivity)
  have := mul_nonneg d0 l0.le
  linarith only [a,e,this,l0]

/-- **In every dimension d ≥ 3 the string tension is at most a constant times
l^(d-1) log(1/l)^(d-2).** -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_dim_log (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 10 * (Extra.D+2) * ((Fintype.card N : ℝ)^2/β) *
      (829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((Fintype.card N : ℝ)^2/β) *
        Real.log (1/((Fintype.card N : ℝ)^2/β)))^(Extra.D+1) := by
  have e : 829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((Fintype.card N : ℝ)^2/β) =
      18 * (ratio * 11520000 * ((Fintype.card N : ℝ)^2/β)) := by rw [ratio_eq]; ring
  rw [e]
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have r2 : 1 ≤ ratio * 11520000 := by linarith only [r1,d0]
  have al := le_mul_of_one_le_left l0.le r2
  rcases le_or_gt (4 * (ratio * 11520000 * ((Fintype.card N : ℝ)^2/β))) 1 with s | s
  · obtain ⟨j,j1,b,c⟩ := widest_log l0 al s
    have p1 : 2 ≤ 2^j := by
      calc 2 = 2^1 := rfl
        _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) j1
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 2^j by omega)
    have hw' : (2:ℝ)^j = w+1 := by exact_mod_cast hw
    have k := h.loop_log hb (r := w+1) (T := w+1) (Nat.le_add_left 1 w) le_rfl
    rw [← hw,Nat.clog_pow 2 j (by norm_num),hw] at k
    push_cast at k
    rw [hw'] at b c
    rw [add_sub_cancel_right] at c
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine box_bound h hb (by omega) (C := 11520000*(1+j)) (by nlinarith only [j0]) ?_ ?_ c
    · linarith only [b]
    exact k.trans_eq (by ring)
  refine box_first h hb small ?_
  have t : 1 ≤ Real.log (1/((Fintype.card N : ℝ)^2/β)) := by
    refine log_two_twice.trans (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ l0]
    exact small
  nlinarith only [s,t]

/-- **In dimension 3 the string tension is at most 5·10¹¹ l² log(1/l).** -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_plane (dim : Extra.D = 0) (h : Limit R ν β P)
    (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 5*10^11 * ((Fintype.card N : ℝ)^2/β)^2 *
      Real.log (1/((Fintype.card N : ℝ)^2/β)) := by
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have t : 0 ≤ Real.log (1/((Fintype.card N : ℝ)^2/β)) := by
    refine Real.log_nonneg ((one_le_div l0).mpr ?_)
    linarith only [small,l0]
  have a := h.tension_dim_log hb small
  simp only [dim,Nat.cast_zero,zero_add,pow_one] at a
  refine a.trans ?_
  have := mul_nonneg (pow_pos l0 2).le t
  linarith only [this]

end

section
variable [Deep] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **In every dimension d ≥ 4 the string tension is at most a constant times l^(d-1).** -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_dim (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 10 * (Extra.D+2) * ((Fintype.card N : ℝ)^2/β) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((Fintype.card N : ℝ)^2/β))^(Extra.D+1) := by
  have e : 125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((Fintype.card N : ℝ)^2/β) =
      4 * (ratio * 7840000 * ((Fintype.card N : ℝ)^2/β)) := by rw [ratio_eq]; ring
  rw [e]
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have c0 : 0 < ratio * 7840000 * ((Fintype.card N : ℝ)^2/β) :=
    mul_pos (by linarith only [r1,d0]) l0
  rcases le_or_gt (4 * (ratio * 7840000 * ((Fintype.card N : ℝ)^2/β))) 1 with s | s
  · obtain ⟨w,w1,b,c⟩ := widest c0 s
    have k := h.loop_le hb (r := w+1) (T := w+1) (Nat.le_add_left 1 w) le_rfl
    push_cast at k
    exact box_bound h hb w1 (C := 7840000) (by norm_num) b (k.trans_eq (by ring))
      (c.trans (by linarith only [c0]))
  exact box_first h hb small s.le

/-- **In dimension 4 the string tension is at most 7·10²¹ l³.** -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_cube (dim : Extra.D = 1) (h : Limit R ν β P)
    (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 7*10^21 * ((Fintype.card N : ℝ)^2/β)^3 := by
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have a := h.tension_dim hb small
  simp only [dim,Nat.cast_one] at a
  refine a.trans ?_
  have := pow_pos l0 3
  linarith only [this]

end

end
end Theory.WilsonSharp
