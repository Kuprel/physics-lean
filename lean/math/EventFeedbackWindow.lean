import math.EventFeedbackInterval
import math.EventFeedbackSeparate

/-!
# The fourth return bounds the sixth

`EventFeedbackInterval` bounds the vacuum term by the fourth return of the
example. This file carries the same method to the third event, where light time
is `π`, and compares the two gaps in flat space.

Write `D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5` for the gaps between proper time
at the second and third events, in units of `π`, and the calibrated forecasts.
Suppose `0 < |Λ|π² ≤ 1/20`. Then

* `23Λπ²/5 < D₃ < 109Λπ²/20` when `Λ > 0`;
* `24Λπ²/5 < D₃ < 43Λπ²/10` when `Λ < 0`;
* the ratio `D₃/D₂` lies strictly between `21/2` and `29/2`.

So in flat space the fourth return predicts the sixth to within this window.
Under any natural response in a space of curvature `k`, a pair of returns whose
ratio falls outside the window shows `k ≠ 0`.

The proof reuses the barriers of `EventFeedbackInterval` that hold on any
stretch: the floor when `Λ > 0` and the roof when `Λ < 0`. Two new barriers
reach the third event. The roof when `Λ > 0` is certified on a mesh of 35 nodes.
The floor when `Λ < 0` has second derivative exactly `9 - p³/30`, where `p` is
the roof, so it needs no mesh.

The range `|Λ|π² ≤ 1/20` is an assumption of the proof.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## Barriers up to the third event -/

/-- The roof up to the third event when `Λ > 0`. -/
def posRoofLate : List ℝ := [1, 5, 237/50, 9/100, 27/100, 47/100, 1/2, 3/10, 57/100]

/-- The gap polynomial of the late roof when `Λ > 0`. -/
def posRoofLateGap : List ℝ :=
  [0, 0, -24719/250000, -154253/5625000, 5/12, 1487/1500, 26747/18000, 29612/21875,
    18533/26250, 1938661/9000000, 568981/5625000, 24796573/247500000, 17221893/220000000,
    48120037/858000000, 485717/13650000, 19935611/1365000000, 4298839/840000000,
    1496207/340000000, 4717591/1468800000, 1106833/581400000, 232151/213750000,
    6172757/11970000000, 15357/140000000, 13211/161000000, 110901/2024000000, 57/1840000,
    3249/260000000, 6859/975000000]

/-- The floor up to the third event when `Λ < 0`: `1 + 5x` plus the double
antiderivative of `9 - p³/30`, with `p` the roof `negRoof`. -/
def negFloorLate : List ℝ :=
  [1, 5, 269/60, -5027/60000, -29825729/120000000, -264423864683/600000000000,
    -27171239119/60000000000, -4172012867/16800000000, -756058031/13440000000]

/-- The gap polynomial of the late floor when `Λ < 0`. -/
def negFloorLateGap : List ℝ :=
  [0, 0, -97661/1000000, -235769/9000000, 5/12, 1769/1800, 5184973/3600000,
    6742143259/5400000000, 56837618685317/100800000000000, 10519652496223/204120000000000,
    -6141885411619651/68040000000000000, -63958229619440267651/748440000000000000000,
    -83914408330102753931359/1496880000000000000000000,
    -21173268339024377291828533/926640000000000000000000000,
    -5084522172013140106004513/1651104000000000000000000000,
    3648068646145769796876884767/1238328000000000000000000000000,
    1468232222162618303006674418053/508032000000000000000000000000000,
    797523304243920965055040251314159/479808000000000000000000000000000000,
    52097906149159563197115845519283000637/77728896000000000000000000000000000000000,
    50329571872306483242893665489558849/341863200000000000000000000000000000000,
    -15915612911545776489574879575788579/723945600000000000000000000000000000000,
    -1629330022404647165471816444972479/41368320000000000000000000000000000000,
    -3318197584710157583363909834753/142248960000000000000000000000000000,
    -17802673494523224269639350323337/1799449344000000000000000000000000000,
    -3962727453797546266294674933061/1256342814720000000000000000000000000,
    -371916333259424729577943268693/523476172800000000000000000000000000,
    -2384821624394341386186097187/23670226944000000000000000000000000,
    -432180724054753332567243791/63909612748800000000000000000000000]

theorem posFloor_mono_one : MonotoneOn (poly posFloor) (Icc 0 1) :=
  (poly_up posFloor (by norm_num [posFloor])).1.mono Icc_subset_Ici_self

theorem posFloorGap_one : 23/5 < poly posFloorGap 1 := by
  norm_num [posFloorGap, poly]

theorem negRoofGap_one : poly negRoofGap 1 < 24/5 := by
  norm_num [negRoofGap, poly]

theorem posRoofLate_eq (x : ℝ) : poly posRoofLate x = 1 + 5*x + 237/50*x^2 + 9/100*x^3 +
    27/100*x^4 + 47/100*x^5 + 1/2*x^6 + 3/10*x^7 + 57/100*x^8 := by
  simp only [posRoofLate, poly]
  ring

theorem posRoofLate_slope : poly (slope posRoofLate) 0 = 5 := by
  norm_num [posRoofLate, poly, slope, scaled]

theorem posRoofLate_bend (x : ℝ) : poly (slope (slope posRoofLate)) x =
    237/25 + 27/50*x + 81/25*x^2 + 47/5*x^3 + 15*x^4 + 63/5*x^5 + 798/25*x^6 := by
  simp only [posRoofLate, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posRoofLateGap_zero : poly posRoofLateGap 0 = 0 ∧ poly (slope posRoofLateGap) 0 = 0 ∧
    poly (slope (slope posRoofLateGap)) 0 = -24719/125000 := by
  norm_num [posRoofLateGap, poly, slope, scaled]

theorem posRoofLateGap_bend (x : ℝ) : poly (slope (slope (slope posRoofLateGap))) x =
    2/3*poly posRoofLate x^3 + -259751/312500 := by
  simp only [posRoofLateGap, posRoofLate, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posRoofLateGap_third : 0 < poly posRoofLateGap (1/3) := by
  norm_num [posRoofLateGap, poly]

theorem posRoofLateGap_one : poly posRoofLateGap 1 < 109/20 := by
  norm_num [posRoofLateGap, poly]

/-- The late roof mesh when `Λ > 0`: `p'' ≥ 9 + (2p³/3 - 3/25)/20` for the roof `p`. -/
theorem posRoofLate_mesh : Mesh
    (fun x => 237/25 + 27/50*x + 81/25*x^2 + 47/5*x^3 + 15*x^4 + 63/5*x^5 + 798/25*x^6)
    (fun x => 9 + (2/3*(1 + 5*x + 237/50*x^2 + 9/100*x^3 + 27/100*x^4 + 47/100*x^5 +
      1/2*x^6 + 3/10*x^7 + 57/100*x^8)^3 - 3/25)/20) 0
    [1/8, 1/4, 5/16, 11/32, 3/8, 13/32, 7/16, 15/32, 1/2, 17/32, 9/16, 19/32, 5/8, 21/32,
      11/16, 23/32, 3/4, 25/32, 13/16, 27/32, 7/8, 57/64, 29/32, 59/64, 15/16, 61/64,
      123/128, 31/32, 125/128, 63/64, 253/256, 127/128, 255/256, 511/512, 1] := by
  norm_num [Mesh]

theorem posRoofLate_holds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + (2/3*(1 + 5*x + 237/50*x^2 + 9/100*x^3 + 27/100*x^4 + 47/100*x^5 + 1/2*x^6 +
      3/10*x^7 + 57/100*x^8)^3 - 3/25)/20 ≤
    237/25 + 27/50*x + 81/25*x^2 + 47/5*x^3 + 15*x^4 + 63/5*x^5 + 798/25*x^6 := by
  have hP : MonotoneOn (fun x : ℝ =>
      237/25 + 27/50*x + 81/25*x^2 + 47/5*x^3 + 15*x^4 + 63/5*x^5 + 798/25*x^6) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show 237/25 + 27/50*u + 81/25*u^2 + 47/5*u^3 + 15*u^4 + 63/5*u^5 + 798/25*u^6 ≤
      237/25 + 27/50*v + 81/25*v^2 + 47/5*v^3 + 15*v^4 + 63/5*v^5 + 798/25*v^6
    gcongr
  have hN : MonotoneOn (fun x : ℝ => 9 + (2/3*(1 + 5*x + 237/50*x^2 + 9/100*x^3 +
      27/100*x^4 + 47/100*x^5 + 1/2*x^6 + 3/10*x^7 + 57/100*x^8)^3 - 3/25)/20) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show 9 + (2/3*(1 + 5*u + 237/50*u^2 + 9/100*u^3 + 27/100*u^4 + 47/100*u^5 + 1/2*u^6 +
        3/10*u^7 + 57/100*u^8)^3 - 3/25)/20 ≤
      9 + (2/3*(1 + 5*v + 237/50*v^2 + 9/100*v^3 + 27/100*v^4 + 47/100*v^5 + 1/2*v^6 +
        3/10*v^7 + 57/100*v^8)^3 - 3/25)/20
    gcongr
  have h := Mesh.holds hP hN _ 0 le_rfl posRoofLate_mesh x
  simp only [Mesh.last] at h
  exact h hx

theorem negFloorLate_slope : poly (slope negFloorLate) 0 = 5 := by
  norm_num [negFloorLate, poly, slope, scaled]

theorem negFloorLate_rate (x : ℝ) : poly (slope negFloorLate) x = 5 + 9*x -
    (x + 15081/2000*x^2 + 29825729/1000000*x^3 + 264423864683/4000000000*x^4 +
      81513717357/1000000000*x^5 + 4172012867/80000000*x^6 + 756058031/56000000*x^7)/30 := by
  simp only [negFloorLate, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negFloorLate_bend (x : ℝ) :
    poly (slope (slope negFloorLate)) x = 9 - poly negRoof x^3/30 := by
  simp only [negFloorLate, negRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

/-- The rate of the late floor stays positive: `(x + … )/30 ≤ 5 + 9x` on a mesh. -/
theorem negFloorLate_mesh : Mesh (fun x => 5 + 9*x)
    (fun x => (x + 15081/2000*x^2 + 29825729/1000000*x^3 + 264423864683/4000000000*x^4 +
      81513717357/1000000000*x^5 + 4172012867/80000000*x^6 + 756058031/56000000*x^7)/30) 0
    [1/4, 1/2, 3/4, 1] := by
  norm_num [Mesh]

theorem negFloorLate_mono : MonotoneOn (poly negFloorLate) (Icc 0 1) := by
  have hP : MonotoneOn (fun x : ℝ => 5 + 9*x) (Ici 0) := by
    intro u _ v _ uv
    show 5 + 9*u ≤ 5 + 9*v
    linarith
  have hN : MonotoneOn (fun x : ℝ => (x + 15081/2000*x^2 + 29825729/1000000*x^3 +
      264423864683/4000000000*x^4 + 81513717357/1000000000*x^5 + 4172012867/80000000*x^6 +
      756058031/56000000*x^7)/30) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show (u + 15081/2000*u^2 + 29825729/1000000*u^3 + 264423864683/4000000000*u^4 +
        81513717357/1000000000*u^5 + 4172012867/80000000*u^6 + 756058031/56000000*u^7)/30 ≤
      (v + 15081/2000*v^2 + 29825729/1000000*v^3 + 264423864683/4000000000*v^4 +
        81513717357/1000000000*v^5 + 4172012867/80000000*v^6 + 756058031/56000000*v^7)/30
    gcongr
  have h := Mesh.holds hP hN _ 0 le_rfl negFloorLate_mesh
  simp only [Mesh.last] at h
  refine poly_rises (fun x hx => ?_)
  have k : (x + 15081/2000*x^2 + 29825729/1000000*x^3 + 264423864683/4000000000*x^4 +
      81513717357/1000000000*x^5 + 4172012867/80000000*x^6 + 756058031/56000000*x^7)/30 ≤
      5 + 9*x := h x ⟨hx.1.le, hx.2.le⟩
  rw [negFloorLate_rate]
  linarith

theorem negFloorLateGap_zero : poly negFloorLateGap 0 = 0 ∧
    poly (slope negFloorLateGap) 0 = 0 ∧
    poly (slope (slope negFloorLateGap)) 0 = -97661/500000 := by
  norm_num [negFloorLateGap, poly, slope, scaled]

theorem negFloorLateGap_bend (x : ℝ) : poly (slope (slope (slope negFloorLateGap))) x =
    2/3*poly negFloorLate x^3 + -411923/500000 := by
  simp only [negFloorLateGap, negFloorLate, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negFloorLateGap_third : poly negFloorLateGap (1/3) < 0 := by
  norm_num [negFloorLateGap, poly]

theorem negFloorLateGap_one : 43/10 < poly negFloorLateGap 1 := by
  norm_num [negFloorLateGap, poly]

/-! ## The third event in light units -/

namespace Flat
variable {X T a R w : ℝ → ℝ} {K L b : ℝ}

/-- When `0 < L ≤ 1/20` and light time at `b` is `1`, the readings of the example
put `T(b) - 5` strictly between `23L/5` and `109L/20`. -/
theorem above_late (U : Flat X T a R w K L b) {s : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (Xb : X b = 1) (l₀ : 0 < L) (l₁ : L ≤ 1/20) :
    23/5*L < T b - 5 ∧ T b - 5 < 109/20*L := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  have Xb' : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  obtain ⟨H5, Hlo, Klo⟩ := U.rate_above hs Xs Ts l₀ (by linarith)
  -- The floor of `EventFeedbackInterval` holds on the whole stretch.
  have P4 := U.lower hb (β := posFloor) (by norm_num [posFloor, poly])
    (by rw [posFloor_slope]; linarith)
    (fun y hy => by
      rw [posFloor_bend]
      have := mul_nonneg l₀.le (pow_nonneg (by linarith [a₁ y hy] : (0:ℝ) ≤ a y) 3)
      linarith)
  have lo := U.track_to hs Xs Ts (ε := 1) (c₂ := -97029/500000) (c₃ := -1023261/1250000)
    (β := posFloor) (ψ := posFloorGap) (by norm_num [posFloor, poly])
    posFloorGap_zero.1 posFloorGap_zero.2.1 posFloorGap_zero.2.2 posFloorGap_bend
    (U.cubes_lower (by linarith) posFloor_mono_one (by norm_num [posFloor, poly]) Xb' P4.1 P4.2)
    (fun p => by
      rw [Kl]
      nlinarith [sq_nonneg (R 0 - 5)])
    (by
      have := mul_neg_of_pos_of_neg l₀ posFloorGap_third
      linarith)
  -- A roof up to the third event, by a first exit.
  have P5 := U.upper hb (β := posRoofLate) (by norm_num [posRoofLate, poly])
    (by rw [posRoofLate_slope]; exact H5)
    (fun y hy le => by
      rw [posRoofLate_bend]
      obtain ⟨x₀, x₁⟩ := Xb' y hy
      have m := posRoofLate_holds ⟨x₀, x₁⟩
      rw [← posRoofLate_eq] at m
      have a0 : 0 ≤ a y := by linarith [a₁ y hy]
      have p1 : 1 ≤ poly posRoofLate (X y) := by linarith [a₁ y hy]
      have a3 : a y^3 ≤ poly posRoofLate (X y)^3 := pow_le_pow_left₀ a0 le 3
      have p3 : 1 ≤ poly posRoofLate (X y)^3 := one_le_pow₀ p1
      have H2 : R 0^2 < 25 := by nlinarith
      rw [Kl]
      nlinarith [mul_le_mul_of_nonneg_left a3 l₀.le, mul_le_mul_of_nonneg_right l₁
        (by linarith : (0:ℝ) ≤ 2/3*poly posRoofLate (X y)^3 - 3/25)])
  have hi := U.track_to hs Xs Ts (ε := -1) (c₂ := -24719/125000) (c₃ := -259751/312500)
    (β := posRoofLate) (ψ := posRoofLateGap) (by norm_num [posRoofLate, poly])
    posRoofLateGap_zero.1 posRoofLateGap_zero.2.1 posRoofLateGap_zero.2.2 posRoofLateGap_bend
    (U.cubes_upper (by linarith) P5.1 P5.2)
    (fun p => by
      have hl : R 0 < 5 + L*(-24719/125000) := by linarith
      have h2 := pow_lt_pow_left₀ hl H₀.le (by norm_num : (2:ℕ) ≠ 0)
      have LL := mul_le_mul_of_nonneg_left l₁ l₀.le
      rw [Kl]
      nlinarith)
    (by
      have := mul_pos l₀ posRoofLateGap_third
      linarith)
  rw [Xb] at lo hi
  norm_num at lo hi
  constructor
  · have := mul_lt_mul_of_pos_left posFloorGap_one l₀
    linarith
  · have := mul_lt_mul_of_pos_left posRoofLateGap_one l₀
    linarith

/-- When `-1/20 ≤ L < 0`, proper time at the second event is at most `8/3` and
light time at `b` is `1`, the readings of the example put `T(b) - 5` strictly
between `24L/5` and `43L/10`. -/
theorem below_late (U : Flat X T a R w K L b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (Xb : X b = 1)
    (l₀ : L < 0) (l₁ : -1/20 ≤ L) :
    24/5*L < T b - 5 ∧ T b - 5 < 43/10*L := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  have Xb' : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  obtain ⟨H5, H5027⟩ := U.rate_below hs Xs Ts ht Xt Tt l₀ (by linarith)
  -- The roof of `EventFeedbackInterval` holds on the whole stretch.
  have N5 := U.upper hb (β := negRoof) (by norm_num [negRoof, poly])
    (by rw [negRoof_slope]; exact H5027)
    (fun y hy _ => by
      rw [negRoof_bend]
      have : L*a y^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg l₀.le
        (pow_nonneg (by linarith [a₁ y hy]) 3)
      have H2 : R 0^2 < 25270729/1000000 := by nlinarith
      rw [Kl]
      linarith)
  have up := U.track_to hs Xs Ts (ε := 1) (c₂ := -197297/1000000) (c₃ := -2075673/2500000)
    (β := negRoof) (ψ := negRoofGap) (by norm_num [negRoof, poly])
    negRoofGap_zero.1 negRoofGap_zero.2.1 negRoofGap_zero.2.2 negRoofGap_bend
    (U.cubes_upper (by linarith) N5.1 N5.2)
    (fun p => by
      rw [Kl]
      nlinarith [sq_nonneg (R 0 - 5)])
    (by
      have := mul_neg_of_neg_of_pos l₀ negRoofGap_third
      linarith)
  -- A floor up to the third event.
  have N6 := U.lower hb (β := negFloorLate) (by norm_num [negFloorLate, poly])
    (by rw [negFloorLate_slope]; linarith)
    (fun y hy => by
      rw [negFloorLate_bend]
      have g := N5.2 y hy
      have a0 : 0 ≤ a y := by linarith [a₁ y hy]
      have a3 : a y^3 ≤ poly negRoof (X y)^3 := pow_le_pow_left₀ a0 (by linarith) 3
      have p3 : 0 ≤ poly negRoof (X y)^3 := (pow_nonneg a0 3).trans a3
      have H2 : 25 < R 0^2 := by nlinarith
      rw [Kl]
      nlinarith [mul_le_mul_of_nonpos_left a3 l₀.le, mul_le_mul_of_nonneg_right l₁ p3])
  have lo := U.track_to hs Xs Ts (ε := -1) (c₂ := -97661/500000) (c₃ := -411923/500000)
    (β := negFloorLate) (ψ := negFloorLateGap) (by norm_num [negFloorLate, poly])
    negFloorLateGap_zero.1 negFloorLateGap_zero.2.1 negFloorLateGap_zero.2.2
    negFloorLateGap_bend
    (U.cubes_lower (by linarith) negFloorLate_mono (by norm_num [negFloorLate, poly]) Xb'
      N6.1 N6.2)
    (fun p => by
      have hl : R 0 < 5 + L*(-97661/500000) := by linarith
      have h2 := pow_lt_pow_left₀ hl H₀.le (by norm_num : (2:ℕ) ≠ 0)
      have LL := mul_le_mul_of_nonpos_left l₁ l₀.le
      rw [Kl]
      nlinarith)
    (by
      have := mul_pos_of_neg_of_neg l₀ negFloorLateGap_third
      linarith)
  rw [Xb] at up lo
  norm_num at up lo
  constructor
  · have := mul_lt_mul_of_neg_left negRoofGap_one l₀
    linarith
  · have := mul_lt_mul_of_neg_left negFloorLateGap_one l₀
    linarith

end Flat

/-! ## The example -/

/-- Under any natural response with `|Λ|π² ≤ 1/20`, add a light return of
`121/625` at a third event to the readings of `probe_interval`. Then, with
`D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5`, `D₃` lies strictly between `23Λπ²/5`
and `109Λπ²/20` when `Λ > 0`, and strictly between `24Λπ²/5` and `43Λπ²/10` when
`Λ < 0`. Unless `Λ = 0`, `D₂` is nonzero and `D₃/D₂` lies strictly between
`21/2` and `29/2`. -/
theorem probe_window {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) :
    (0 < Λ → 23/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 109/20*(Λ*π^2)) ∧
    (Λ < 0 → 24/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 43/10*(Λ*π^2)) ∧
    (Λ ≠ 0 → C.τ t/π - 20/9 ≠ 0 ∧ 21/2 < (C.τ w/π - 5)/(C.τ t/π - 20/9) ∧
      (C.τ w/π - 5)/(C.τ t/π - 20/9) < 29/2) := by
  have π₀ := pi_pos
  obtain ⟨ηs, τs, ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have tw : t < w := (C.light_increases.lt_iff_lt u uw).mp (by rw [ηt, ηw]; linarith)
  have U := probe_light_units e r uw
  have hs : s ∈ Icc 0 w := ⟨s₀.le, (st.trans tw).le⟩
  have ht : t ∈ Icc 0 w := ⟨(s₀.trans st).le, tw.le⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xt : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tt : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have Xw : C.η w/π = 1 := by rw [ηw, div_self π₀.ne']
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨pos, neg⟩ := probe_interval e r us l₀ l₁ m₁ u b₀ b₁ n₁ L M N (by linarith)
  have late_pos : 0 < Λ → 23/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 109/20*(Λ*π^2) := by
    intro p
    rw [abs_of_pos p] at small
    exact U.above_late hs Xs Ts Xw (mul_pos p π₂) small
  have late_neg : Λ < 0 → 24/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 43/10*(Λ*π^2) := by
    intro p
    rw [abs_of_neg p] at small
    exact U.below_late hs Xs Ts ht Xt Tt Xw (mul_neg_of_neg_of_pos p π₂) (by linarith)
  refine ⟨late_pos, late_neg, fun Λ₀ => ?_⟩
  rcases Λ₀.lt_or_gt with p | p
  · obtain ⟨h₁, h₂⟩ := neg p
    obtain ⟨k₁, k₂⟩ := late_neg p
    have q := mul_neg_of_neg_of_pos p π₂
    have D₀ : C.τ t/π - 20/9 < 0 := by linarith
    refine ⟨D₀.ne, ?_, ?_⟩
    · rw [lt_div_iff_of_neg D₀]
      linarith
    · rw [div_lt_iff_of_neg D₀]
      linarith
  · obtain ⟨h₁, h₂⟩ := pos p
    obtain ⟨k₁, k₂⟩ := late_pos p
    have q := mul_pos p π₂
    have D₀ : 0 < C.τ t/π - 20/9 := by linarith
    refine ⟨D₀.ne', ?_, ?_⟩
    · rw [lt_div_iff₀ D₀]
      linarith
    · rw [div_lt_iff₀ D₀]
      linarith

/-- The window is a test of flatness. Under any natural response with
`|Λ|π² ≤ 1/20`, in a space of curvature `k`, take the readings of
`probe_window` with the matter phase at the second event in its second half
cycle. If `D₂ = τ_t/π - 20/9` is nonzero and `D₃/D₂` lies outside the open
window from `21/2` to `29/2`, then `k ≠ 0`. -/
theorem probe_detects {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) (D₀ : C.τ t/π - 20/9 ≠ 0)
    (out : (C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 21/2 ∨
      29/2 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9)) : k ≠ 0 := by
  have π₀ := pi_pos
  rintro rfl
  have rf := r.flat
  have Λ₀ : Λ ≠ 0 := by
    intro z
    have h₂ := ((probe_vacuum e rf us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1).mp z
    have O₂ := probe_order rf.toMotion u n₀ n₁
    have τt : C.τ t = 20*π/9 := by
      rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
      · exact absurd h₂ (O₂.2 h).ne
      · exact h
      · exact absurd h₂ (O₂.1 h).ne'
    apply D₀
    rw [sub_eq_zero, div_eq_iff π₀.ne', τt]
    ring
  obtain ⟨-, -, h⟩ := probe_window e rf us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small
  obtain ⟨-, h₁, h₂⟩ := h Λ₀
  rcases out with o | o <;> linarith

end
end Theory.EventGeometry.Feedback
