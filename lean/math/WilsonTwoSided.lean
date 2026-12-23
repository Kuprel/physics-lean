import math.WilsonPlaneFrames
import math.WilsonPerimeter

/-!
# The mean Wilson loop at weak coupling, up to constants

Let the gauge group have generators with the Casimir sum C (`math.WilsonGenerators`), and let
l = N²/β. For loops with the sides T ≤ r the loss 1 - W lies between two constant multiples of

* min(1, l r) in every dimension d ≥ 4 (`Limit.two_sided`),
* min(1, l r (1 + log T)) in dimension 3 (`Limit.two_sided_plane`).

The upper bounds are those of `math.WilsonPerimeter`. They hold for every compact group. The lower
bounds are new here. They hold for all l and fail for finite groups, which have no generators.
-/

set_option autoImplicit false

namespace Theory.WilsonTwoSided
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonLoopBound
open Theory.WilsonPlaneFrames Theory.LogarithmicCutoff
noncomputable section

/-- A mean loop with y W² ≤ Q (1 - W²) is not close to one. -/
theorem loss_low {W y Q : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y) (h : y * W^2 ≤ Q * (1 - W^2)) :
    min (1/2) (y / (8*Q)) ≤ 1 - W := by
  rcases lt_or_ge W (1/2) with a | a
  · exact (min_le_left _ _).trans (by linarith only [a])
  have b : W ≤ 1 := by
    by_contra k
    push Not at k
    have c : 1 < W^2 := by nlinarith only [k]
    have d : Q * (1 - W^2) < 0 := mul_neg_of_pos_of_neg hQ (by linarith only [c])
    have e : 0 ≤ y * W^2 := mul_nonneg hy (sq_nonneg W)
    linarith only [h,d,e]
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have c : y * (1/4) ≤ y * W^2 := mul_le_mul_of_nonneg_left (by nlinarith only [a]) hy
  have d : Q * (1 - W^2) ≤ Q * (2 * (1 - W)) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [b]) hQ.le
  linarith only [h,c,d]

theorem clog_log {T : ℕ} (h : 1 ≤ T) : 1 + (Nat.clog 2 T : ℝ) ≤ 2 * (1 + Real.log T) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have a := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
  have c1 : 1 ≤ Nat.clog 2 T := Nat.clog_pos (by norm_num) h
  have b : ((2:ℝ))^(Nat.clog 2 T - 1) ≤ T := by exact_mod_cast a.le
  have c := Real.log_le_log (by positivity) b
  rw [Real.log_pow,Nat.cast_sub c1,Nat.cast_one] at c
  have d := Real.log_two_gt_d9
  have e : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have f : (1:ℝ) ≤ Nat.clog 2 T := by exact_mod_cast c1
  nlinarith only [c,d,e,f]

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [Extra] in
theorem divide_side {A Q W : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (h : A * (T * W)^2 ≤ T * Q * (1 - W^2)) : A * T * W^2 ≤ Q * (1 - W^2) := by
  have t : (0:ℝ) < T := by exact_mod_cast hT
  refine le_of_mul_le_mul_left ?_ t
  linarith only [h]

/-- **A lower bound for the loss in every dimension.** -/
theorem _root_.Theory.WilsonVacuum.Limit.loss_side (g : Generators R K C) (hC : 0 < C)
    (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T) :
    min (1/2) (C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T / (16 * (Extra.D + 2))) ≤
      1 - mean R P r T := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have a := loss_low (by positivity) (by positivity) (divide_side hT (single g hC h hb hr T))
  refine (le_of_eq ?_).trans a
  congr 2
  ring

/-- **The logarithm in dimension 3**, for loops with one side r ≤ 1/(8l). -/
theorem _root_.Theory.WilsonVacuum.Limit.loss_plane (dim : Extra.D = 0) (g : Generators R K C)
    (hC : 0 < C) (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (small : 8 * ((Fintype.card N : ℝ)^2 / β) * r ≤ 1) :
    min (1/2) (C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T * (1 + Real.log r) / 7840) ≤
      1 - mean R P r T := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M,hM,m4,lev⟩ := choose_radius hr
  have k := one_le_level hM
  have m4' : (M:ℝ)^4 ≤ r := by exact_mod_cast m4
  have Mr : M ≤ r := by
    refine le_trans ?_ m4
    calc M = M^1 := (pow_one M).symm
      _ ≤ M^4 := Nat.pow_le_pow_right hM (by norm_num)
  have p := plane dim g hC h hb hM Mr
    ((mul_le_mul_of_nonneg_left m4' (by positivity)).trans small) T
  have a := loss_low (by positivity) (by positivity) (divide_side hT p)
  refine (min_le_min_left _ ?_).trans a
  have y0 : 0 ≤ C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T := by positivity
  have e : C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T / (8 * (196 / level M)) =
      C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * T * (5 * level M) / 7840 := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lev y0) (by norm_num)

/-- **The mean loop in dimension 3.** Its loss is of the order of the coupling times the longer
side times the logarithm of the shorter side, until it is of order one. -/
theorem _root_.Theory.WilsonVacuum.Limit.two_sided_plane (dim : Extra.D = 0)
    (g : Generators R K C) (hC : 0 < C) (hN : C ≤ Fintype.card N) (h : Limit R ν β P)
    (hb : 0 < β) {r T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r) :
    C / Fintype.card N / 7840 * min 1 ((Fintype.card N : ℝ)^2 / β * r * (1 + Real.log T)) ≤
        1 - mean R P r T ∧
      1 - mean R P r T ≤
        23040000 * min 1 ((Fintype.card N : ℝ)^2 / β * r * (1 + Real.log T)) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have r1 : 1 ≤ r := hT.trans hr
  have k1 : C / Fintype.card N ≤ 1 := (div_le_one n0).mpr hN
  have k0 : 0 < C / Fintype.card N := div_pos hC n0
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have L0 : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have r0 : (1:ℝ) ≤ r := by exact_mod_cast r1
  have hr' : (T:ℝ) ≤ r := by exact_mod_cast hr
  constructor
  · rw [h.mean_symm r T]
    set κ := C / (Fintype.card N : ℝ)
    set l := (Fintype.card N : ℝ)^2 / β
    set y := l * r * (1 + Real.log T) with hy
    have y0 : 0 ≤ y := by positivity
    have m0 : 0 ≤ min 1 y := le_min zero_le_one y0
    have half : κ / 7840 * min 1 y ≤ 1/2 := by
      have := mul_le_mul k1 (min_le_left 1 y) m0 zero_le_one
      linarith only [this]
    rcases le_total (8 * l * T) 1 with s | s
    · refine (le_min half ?_).trans (h.loss_plane dim g hC hb hT r1 s)
      have := mul_le_mul_of_nonneg_left (min_le_right 1 y) k0.le
      rw [hy] at this
      linarith only [this]
    refine (le_min half ?_).trans (h.loss_side g hC hb hT r1)
    have a : 1 ≤ 8 * l * r := s.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
    have b := mul_le_mul_of_nonneg_left (min_le_left 1 y) k0.le
    have c := mul_le_mul_of_nonneg_left a k0.le
    rw [dim,Nat.cast_zero,zero_add]
    have d : κ * l * r / (16 * 2) = κ * (8 * l * r) / 256 := by ring
    rw [d]
    linarith only [b,c,k0]
  have a := h.loop_log hb r1 hr
  have b := clog_log hT
  have c := (mean_form h hb.le r).nonneg T
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min (by linarith only [c]) (a.trans ?_)
  have d := mul_le_mul_of_nonneg_right b (show 0 ≤ (Fintype.card N : ℝ)^2 / β * r by positivity)
  linarith only [d]

end

section
variable [Deep]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The mean loop in every dimension d ≥ 4.** Its loss is of the order of the coupling times
the longer side, until it is of order one. -/
theorem _root_.Theory.WilsonVacuum.Limit.two_sided (g : Generators R K C) (hC : 0 < C)
    (hN : C ≤ Fintype.card N) (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ} (hT : 1 ≤ T)
    (hr : T ≤ r) :
    C / Fintype.card N / (16 * (Extra.D + 2)) * min 1 ((Fintype.card N : ℝ)^2 / β * r) ≤
        1 - mean R P r T ∧
      1 - mean R P r T ≤ 7840000 * min 1 ((Fintype.card N : ℝ)^2 / β * r) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have r1 : 1 ≤ r := hT.trans hr
  have k1 : C / Fintype.card N ≤ 1 := (div_le_one n0).mpr hN
  have k0 : 0 < C / Fintype.card N := div_pos hC n0
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  constructor
  · rw [h.mean_symm r T]
    refine le_trans ?_ (h.loss_side g hC hb hT r1)
    set y := (Fintype.card N : ℝ)^2 / β * r
    have y0 : 0 ≤ y := by positivity
    have m0 : 0 ≤ min 1 y := le_min zero_le_one y0
    have e : C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * r / (16 * (Extra.D + 2)) =
        C / Fintype.card N * y / (16 * (Extra.D + 2)) := by
      simp only [y]
      ring
    rw [e,div_mul_eq_mul_div]
    refine le_min ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right 1 y) k0.le) (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul k1 (min_le_left 1 y) m0 zero_le_one
    linarith only [this,d0]
  have c := (mean_form h hb.le r).nonneg T
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (by linarith only [c]) (h.loop_le hb r1 hr)

end
end
end Theory.WilsonTwoSided
