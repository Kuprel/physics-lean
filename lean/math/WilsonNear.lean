import math.WilsonTwoSided
import math.WilsonBreadth

/-!
# How wide the boxes of the string tension bound can be

The bound σ ≤ 10 (d-1) l/w^(d-2) of `math.WilsonBreadth` needs loops of size w+1 with a mean close
to one. If the gauge group has generators with the Casimir sum C = κ N, then such loops satisfy
κ l r ≤ (d-1)/24 (`near_side`), and κ l r log(1/l) ≤ 28 in dimension 3 (`near_plane`). So these boxes
give σ = O(l^(d-1)), and σ = O(l² log(1/l)) in dimension 3, and nothing better.
-/

set_option autoImplicit false

namespace Theory.WilsonTwoSided
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonLoopBound
open Theory.WilsonPlaneFrames Theory.LogarithmicCutoff
noncomputable section

variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [Extra] in
/-- A mean loop close to one gives a bound for y. -/
theorem near_low {W y Q : ℝ} (hy : 0 ≤ y) (hQ : 0 ≤ Q) (near : 100 * (1 - W) ≤ 1)
    (h : y * W^2 ≤ Q * (1 - W^2)) : y ≤ Q/49 := by
  have a : 9801/10000 ≤ W^2 := by nlinarith only [near,sq_nonneg (W - 99/100)]
  have b := mul_le_mul_of_nonneg_left a hy
  have c := mul_le_mul_of_nonneg_left (show 1 - W^2 ≤ 199/10000 by linarith only [a]) hQ
  linarith only [h,b,c,hQ]

/-- **Loops close to one are not longer than the inverse coupling.** -/
theorem _root_.Theory.WilsonVacuum.Limit.near_side (g : Generators R K C) (hC : 0 < C)
    (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (near : 100 * (1 - mean R P r T) ≤ 1) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T ≤ (Extra.D + 2) / 24 := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have a := near_low (by positivity) (by positivity) near
    (divide_side hT (single g hC h hb hr T))
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  linarith only [a,d0]

/-- **In dimension 3 they are shorter by a logarithm.** -/
theorem _root_.Theory.WilsonVacuum.Limit.near_plane (dim : Extra.D = 0) (g : Generators R K C)
    (hC : 0 < C) (hN : C ≤ Fintype.card N) (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (near : 100 * (1 - mean R P r r) ≤ 1) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * r *
      Real.log (1 / ((Fintype.card N : ℝ)^2 / β)) ≤ 28 := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have k1 : C / Fintype.card N ≤ 1 := (div_le_one n0).mpr hN
  have k0 : 0 < C / Fintype.card N := div_pos hC n0
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have side := h.near_side g hC hb hr hr near
  rw [dim,Nat.cast_zero,zero_add] at side
  have run := fun (M : ℕ) (hM : 1 ≤ M) (Mr : M ≤ r) s => plane dim g hC h hb hM Mr s r
  set κ := C / (Fintype.card N : ℝ)
  set l := (Fintype.card N : ℝ)^2 / β
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have log2 := Real.log_two_lt_d9
  have L0 : 0 ≤ Real.log (1/l) := Real.log_nonneg (by
    rw [le_div_iff₀ l0]
    linarith only [small,l0])
  rcases lt_or_ge 1 (8*l) with big | s
  · have L : Real.log (1/l) ≤ 3 := by
      have a : 1/l ≤ 2^3 := by
        rw [div_le_iff₀ l0]
        linarith only [big]
      have b := Real.log_le_log (by positivity) a
      rw [Real.log_pow] at b
      push_cast at b
      linarith only [b,log2]
    have := mul_le_mul side L L0 (by norm_num)
    linarith only [this]
  -- the radius
  let m := ⌊1/(8*l)⌋₊
  have m1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.mpr (by
    rw [le_div_iff₀ (by positivity)]
    linarith only [s])
  have m1' : (1:ℝ) ≤ m := by exact_mod_cast m1
  have up : 8 * l * m ≤ 1 := by
    have a : (m:ℝ) ≤ 1/(8*l) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at a
    linarith only [a]
  have low : 1/l ≤ 2^4 * m := by
    have a : 1/(8*l) < m + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at a
    rw [div_le_iff₀ l0]
    nlinarith only [a,m1',l0]
  obtain ⟨M,hM,m4,lev⟩ := choose_radius m1
  have H := one_le_level hM
  have HM := level_le M
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have m4' : (M:ℝ)^4 ≤ m := by exact_mod_cast m4
  have L : Real.log (1/l) ≤ 7 * level M := by
    have a := Real.log_le_log (by positivity) low
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at a
    push_cast at a
    linarith only [a,log2,lev,H]
  have s4 : 8 * l * M^4 ≤ 1 := (mul_le_mul_of_nonneg_left m4' (by positivity)).trans up
  rcases le_or_gt M r with Mr | Mr
  · have p := near_low (by positivity) (by positivity) near (divide_side hr (run M hM Mr s4))
    have q : κ * l * r * level M ≤ 4 := by
      have a := mul_le_mul_of_nonneg_right p (show 0 ≤ level M by linarith only [H])
      refine a.trans_eq ?_
      field_simp
      norm_num
    have a := mul_le_mul_of_nonneg_left L (show 0 ≤ κ * l * r by positivity)
    linarith only [a,q]
  have a : (r:ℝ) ≤ M := by exact_mod_cast Mr.le
  have b : κ * l * r ≤ 1 * l * M := by gcongr
  have c : Real.log (1/l) ≤ 7 * M := by linarith only [L,HM]
  have d := mul_le_mul b c L0 (by positivity)
  have e : (M:ℝ)^2 ≤ M^4 := pow_le_pow_right₀ M1 (by norm_num)
  have f := mul_le_mul_of_nonneg_left e l0.le
  linarith only [d,f,s4]

end
end Theory.WilsonTwoSided
