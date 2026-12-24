import math.EventFeedbackBent

/-!
# Brackets in a closed space

`EventFeedbackBent` sets up the barrier method with curvature. This file
carries it out when the curvature is positive, `0 < k ≤ 1/3` in units of
`1/π²`, for each sign of the vacuum term with `|Λ|π² ≤ 1/30`.

In each quadrant a floor and a roof of degree at most 7 hold the scale up to light
time `1`. Each is certified on two corners of the quadrant by mesh
certificates of at most 64 nodes. Two chains of differences, with gap
polynomials for the vacuum term and for the curvature, then bound
`D₂ = T(t) - 20/9` and `D₃ = T(b) - 5` above and below by linear forms in
`L = Λπ²` and the curvature term. The coefficients are rounded outward to
three decimals.

The ranges of `Λ` and `k` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The quadrant `Λ ≥ 0` and `k > 0` -/

/-- The floor when `Λ ≥ 0` and `k > 0`. -/
def posClosedFloor : List ℝ :=
  [1, 374363/75000, 22053/5000, (-2763/10000), (-133/1000), 0, 0, (-103/10000)]

/-- The roof when `Λ ≥ 0` and `k > 0`. -/
def posClosedRoof : List ℝ :=
  [1, 251611/50000, 5649/1250, 91/10000, 4647/10000, 0, 0, 8247/10000]

/-- The second derivative of `posClosedFloor` is `22053/2500` minus this. -/
def posClosedFloorDown : List ℝ :=
  [0, 8289/5000, 399/250, 0, 0, 2163/5000]

/-- The second derivative of `posClosedRoof`. -/
def posClosedRoofBend : List ℝ :=
  [5649/625, 273/5000, 13941/2500, 0, 0, 173187/5000]

theorem posClosedFloor_bend (x : ℝ) :
    poly (slope (slope posClosedFloor)) x = 22053/2500 - poly posClosedFloorDown x := by
  simp only [posClosedFloor, posClosedFloorDown, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedRoof_bend (x : ℝ) :
    poly (slope (slope posClosedRoof)) x = poly posClosedRoofBend x := by
  simp only [posClosedRoof, posClosedRoofBend, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedFloor_rate (x : ℝ) :
    poly (slope posClosedFloor) x = 374363/75000 + 22053/2500*x -
        (8289/10000*x^2 + 133/250*x^3 + 721/10000*x^6) := by
  simp only [posClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedFloor_mono : MonotoneOn (poly posClosedFloor) (Icc 0 1) := by
  refine poly_rises (fun x hx => ?_)
  rw [posClosedFloor_rate]
  have h2 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (2:ℕ) ≠ 0)
  have h3 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (3:ℕ) ≠ 0)
  have h6 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (6:ℕ) ≠ 0)
  linarith [hx.1, hx.2]

theorem posClosedFloor_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly posClosedFloor x := by
  have h := posClosedFloor_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly posClosedFloor 0 = 1 := by norm_num [posClosedFloor, poly]
  linarith

theorem posClosedRoof_mono : MonotoneOn (poly posClosedRoof) (Icc 0 1) :=
  (poly_up posClosedRoof (by norm_num [posClosedRoof])).1.mono Icc_subset_Ici_self

theorem posClosedRoof_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly posClosedRoof x := by
  have h := posClosedRoof_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly posClosedRoof 0 = 1 := by norm_num [posClosedRoof, poly]
  linarith

/-- When `Λ ≥ 0` and `k > 0`, the second derivative of the floor stays below the push bound
at no vacuum term. -/
theorem posClosedFloor_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope posClosedFloor)) x ≤ 9 + 18/5*(159/2000*1/3) +
        1/3*(9/25 - poly posClosedRoof x) := by
  have hP : MonotoneOn (fun x => 46077/5000 + poly posClosedFloorDown x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posClosedFloorDown (by norm_num [posClosedFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show 46077/5000 + poly posClosedFloorDown u ≤ 46077/5000 + poly posClosedFloorDown v
    linarith
  have hN : MonotoneOn (fun x => 22053/2500 + 1/3*poly posClosedRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posClosedRoof_mono hu hv uv
    show 22053/2500 + 1/3*poly posClosedRoof u ≤ 22053/2500 + 1/3*poly posClosedRoof v
    linarith
  have m : Mesh (fun x => 46077/5000 + poly posClosedFloorDown x)
      (fun x => 22053/2500 + 1/3*poly posClosedRoof x) 0
      [1/32, 1/16, 3/32, 7/64, 1/8, 9/64, 5/32, 11/64, 3/16, 13/64, 7/32, 15/64, 1/4, 17/64,
      9/32, 19/64, 5/16, 21/64, 11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16, 29/64, 15/32,
      31/64, 1/2, 33/64, 17/32, 35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64, 21/32, 43/64,
      11/16, 45/64, 23/32, 47/64, 3/4, 49/64, 25/32, 51/64, 13/16, 53/64, 27/32, 55/64, 7/8,
      57/64, 29/32, 59/64, 15/16, 61/64, 31/32, 63/64, 1] := by
    norm_num [Mesh, poly, posClosedFloorDown, posClosedRoof]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posClosedFloor_bend]
  linarith

/-- When `Λ ≥ 0` and `k > 0`, the second derivative of the floor stays below the push bound
at the largest vacuum term. -/
theorem posClosedFloor_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope posClosedFloor)) x ≤ 9 + 18/5*((-1271/5000)*1/30 + 159/2000*1/3) +
        1/30*(2/3*poly posClosedFloor x^3 - 3/25) + 1/3*(9/25 - poly posClosedRoof x) := by
  have hP :
      MonotoneOn (fun x => 286903/31250 + poly posClosedFloorDown x + 1/45*poly posClosedFloor x^3)
      (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posClosedFloorDown (by norm_num [posClosedFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    have m0 := posClosedFloor_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [posClosedFloor_one hu]) m0 3
    show 286903/31250 + poly posClosedFloorDown u + 1/45*poly posClosedFloor u^3 ≤ 286903/31250 +
        poly posClosedFloorDown v + 1/45*poly posClosedFloor v^3
    linarith
  have hN : MonotoneOn (fun x => 22053/2500 + 1/3*poly posClosedRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posClosedRoof_mono hu hv uv
    show 22053/2500 + 1/3*poly posClosedRoof u ≤ 22053/2500 + 1/3*poly posClosedRoof v
    linarith
  have m : Mesh (fun x => 286903/31250 + poly posClosedFloorDown x + 1/45*poly posClosedFloor x^3)
      (fun x => 22053/2500 + 1/3*poly posClosedRoof x) 0
      [1/64, 1/32, 1/16, 3/32, 1/8, 5/32, 3/16, 1/4, 3/8, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, posClosedFloor, posClosedFloorDown, posClosedRoof]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posClosedFloor_bend]
  linarith

/-- When `Λ ≥ 0` and `k > 0`, the second derivative of the roof stays above the push bound
at no vacuum term. -/
theorem posClosedRoof_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*(483/5000*0) + 9/25*124523281/90000000000 + 0*(9/25 - poly posClosedFloor x) ≤
        poly (slope (slope posClosedRoof)) x := by
  have hP : MonotoneOn (fun x => poly posClosedRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posClosedRoofBend (by norm_num [posClosedRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posClosedRoofBend u ≤ poly posClosedRoofBend v
    linarith
  have hN : MonotoneOn (fun _ : ℝ => (2250124523281/250000000000 : ℝ)) (Icc 0 1) := monotoneOn_const
  have m : Mesh (fun x => poly posClosedRoofBend x)
      (fun _ => 2250124523281/250000000000) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, posClosedRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posClosedRoof_bend]
  linarith

/-- When `Λ ≥ 0` and `k > 0`, the second derivative of the roof stays above the push bound
at the largest vacuum term. -/
theorem posClosedRoof_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*((-1499/10000)*1/30 + 483/5000*0) + 9/25*124523281/90000000000 +
        1/30*(2/3*poly posClosedRoof x^3 - 3/25) + 0*(9/25 - poly posClosedFloor x) ≤
        poly (slope (slope posClosedRoof)) x := by
  have hP : MonotoneOn (fun x => poly posClosedRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posClosedRoofBend (by norm_num [posClosedRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posClosedRoofBend u ≤ poly posClosedRoofBend v
    linarith
  have hN : MonotoneOn (fun x => 2244627523281/250000000000 + 1/45*poly posClosedRoof x^3)
      (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posClosedRoof_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [posClosedRoof_one hu]) m0 3
    show 2244627523281/250000000000 + 1/45*poly posClosedRoof u^3 ≤ 2244627523281/250000000000 +
        1/45*poly posClosedRoof v^3
    linarith
  have m : Mesh (fun x => poly posClosedRoofBend x)
      (fun x => 2244627523281/250000000000 + 1/45*poly posClosedRoof x^3) 0
      [1/16, 3/32, 1/8, 5/32, 3/16, 13/64, 7/32, 15/64, 1/4, 17/64, 9/32, 19/64, 5/16, 21/64,
      11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16, 29/64, 15/32, 31/64, 1/2, 33/64, 17/32,
      35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64, 21/32, 43/64, 11/16, 45/64, 23/32, 47/64,
      3/4, 25/32, 13/16, 27/32, 7/8, 57/64, 29/32, 59/64, 15/16, 61/64, 31/32, 63/64, 1] := by
    norm_num [Mesh, poly, posClosedRoof, posClosedRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posClosedRoof_bend]
  linarith

/-- The vacuum gap of the lower bracket when `Λ ≥ 0` and `k > 0`. -/
def posClosedLowVac : List ℝ :=
  [0, 0, (-1942921/20000000), (-11458867/450000000), 374363/900000, 164957280769/168750000000,
    107843238532400147/75937500000000000, 1185494971707919/984375000000000,
    1620987121303421/3150000000000000, 67634994698057/1417500000000000,
    (-8989041591127/300000000000000), (-2953304681441/742500000000000),
    13036494956147/148500000000000000, (-949906677581/2145000000000000),
    (-217633817741/1365000000000000), 5066091/182000000000, 3765947491/560000000000000,
    (-1914461/6000000000000), 2605141817/18360000000000000, 77986759/484500000000000,
    (-3256963/380000000000000), (-10609/3000000000000), 0, 0, (-1092727/18216000000000000)]

/-- The curvature gap of the lower bracket when `Λ ≥ 0` and `k > 0`. -/
def posClosedLowCurv : List ℝ :=
  [0, 0, 55047/1250000, (-504577/9375000), (-251611/1200000), (-1883/25000), (-91/1200000),
    (-1549/700000), 0, 0, (-2749/2400000)]

theorem posClosedLowVac_zero : poly posClosedLowVac 0 = 0 ∧
    poly (slope posClosedLowVac) 0 = 0 ∧
    poly (slope (slope posClosedLowVac)) 0 = (-1942921/10000000) := by
  norm_num [posClosedLowVac, poly, slope, scaled]

theorem posClosedLowVac_bend (x : ℝ) : poly (slope (slope (slope posClosedLowVac))) x =
    2/3*poly posClosedFloor x^3 + (-20486289/25000000) := by
  simp only [posClosedLowVac, posClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedLowCurv_zero : poly posClosedLowCurv 0 = 0 ∧
    poly (slope posClosedLowCurv) 0 = 0 ∧
    poly (slope (slope posClosedLowCurv)) 0 = 55047/625000 := by
  norm_num [posClosedLowCurv, poly, slope, scaled]

theorem posClosedLowCurv_bend (x : ℝ) : poly (slope (slope (slope posClosedLowCurv))) x =
    -poly posClosedRoof x + 1057923/1562500 := by
  simp only [posClosedLowCurv, posClosedRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedLowVac_third : poly posClosedLowVac (1/3) < 0 := by
  norm_num [posClosedLowVac, poly]

theorem posClosedLowCurv_third : poly posClosedLowCurv (1/3) < 0 := by
  norm_num [posClosedLowCurv, poly]

theorem posClosedLowVac_two : 47/125 ≤ poly posClosedLowVac (2/3) := by
  norm_num [posClosedLowVac, poly]

theorem posClosedLowCurv_two : (-6/125) ≤ poly posClosedLowCurv (2/3) := by
  norm_num [posClosedLowCurv, poly]

theorem posClosedLowVac_one : 4423/1000 ≤ poly posClosedLowVac 1 := by
  norm_num [posClosedLowVac, poly]

theorem posClosedLowCurv_one : (-299/1000) ≤ poly posClosedLowCurv 1 := by
  norm_num [posClosedLowCurv, poly]

/-- The vacuum gap of the upper bracket when `Λ ≥ 0` and `k > 0`. -/
def posClosedHighVac : List ℝ :=
  [0, 0, (-987467/10000000), (-1531626430315199/56250000000000000), 251611/600000,
    74606095321/75000000000, 32988632139812131/22500000000000000,
    423188227480829/328125000000000, 2694087846713731/4200000000000000,
    1178682364113007/6300000000000000, 110777380739539/1800000000000000,
    5013797406083/137500000000000, 2209721457260221/49500000000000000,
    64168268093601/1430000000000000, 2267558945411/140000000000000,
    6597263208381/2275000000000000, 164948926003/80000000000000, 114517503873/340000000000000,
    1000181939423/680000000000000, 42689498649/40375000000000, 687687091/380000000000000,
    105352150941/1330000000000000, 0, 0, 62322587247/2024000000000000]

/-- The curvature gap of the upper bracket when `Λ ≥ 0` and `k > 0`. -/
def posClosedHighCurv : List ℝ :=
  [0, 0, 54691/1250000, (-1577842308557/29296875000000), (-374363/1800000), (-7351/100000),
    921/400000, 19/30000, 0, 0, 103/7200000]

theorem posClosedHighVac_zero : poly posClosedHighVac 0 = 0 ∧
    poly (slope posClosedHighVac) 0 = 0 ∧
    poly (slope (slope posClosedHighVac)) 0 = (-987467/5000000) := by
  norm_num [posClosedHighVac, poly, slope, scaled]

theorem posClosedHighVac_bend (x : ℝ) : poly (slope (slope (slope posClosedHighVac))) x =
    2/3*poly posClosedRoof x^3 + (-2593875476771733/3125000000000000) := by
  simp only [posClosedHighVac, posClosedRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedHighCurv_zero : poly posClosedHighCurv 0 = 0 ∧
    poly (slope posClosedHighCurv) 0 = 0 ∧
    poly (slope (slope posClosedHighCurv)) 0 = 54691/625000 := by
  norm_num [posClosedHighCurv, poly, slope, scaled]

theorem posClosedHighCurv_bend (x : ℝ) : poly (slope (slope (slope posClosedHighCurv))) x =
    -poly posClosedFloor x + 3304970191443/4882812500000 := by
  simp only [posClosedHighCurv, posClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posClosedHighVac_third : 0 < poly posClosedHighVac (1/3) := by
  norm_num [posClosedHighVac, poly]

theorem posClosedHighCurv_third : 0 < poly posClosedHighCurv (1/3) := by
  norm_num [posClosedHighCurv, poly]

theorem posClosedHighVac_two : poly posClosedHighVac (2/3) ≤ 399/1000 := by
  norm_num [posClosedHighVac, poly]

theorem posClosedHighCurv_two : poly posClosedHighCurv (2/3) ≤ (-47/1000) := by
  norm_num [posClosedHighCurv, poly]

theorem posClosedHighVac_one : poly posClosedHighVac 1 ≤ 1017/200 := by
  norm_num [posClosedHighVac, poly]

theorem posClosedHighCurv_one : poly posClosedHighCurv 1 ≤ (-36/125) := by
  norm_num [posClosedHighCurv, poly]

/-! ## The quadrant `Λ ≤ 0` and `k > 0` -/

/-- The floor when `Λ ≤ 0` and `k > 0`. -/
def negClosedFloor : List ℝ :=
  [1, 249999/50000, 44139/10000, (-3591/10000), (-2771/10000), (-4423/10000), (-659/5000),
    (-3043/10000)]

/-- The roof when `Λ ≤ 0` and `k > 0`. -/
def negClosedRoof : List ℝ :=
  [1, 94513/18750, 1807/400]

/-- The second derivative of `negClosedFloor` is `44139/5000` minus this. -/
def negClosedFloorDown : List ℝ :=
  [0, 10773/5000, 8313/2500, 4423/500, 1977/500, 63903/5000]

/-- The second derivative of `negClosedRoof`. -/
def negClosedRoofBend : List ℝ :=
  [1807/200]

theorem negClosedFloor_bend (x : ℝ) :
    poly (slope (slope negClosedFloor)) x = 44139/5000 - poly negClosedFloorDown x := by
  simp only [negClosedFloor, negClosedFloorDown, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedRoof_bend (x : ℝ) :
    poly (slope (slope negClosedRoof)) x = poly negClosedRoofBend x := by
  simp only [negClosedRoof, negClosedRoofBend, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedFloor_rate (x : ℝ) :
    poly (slope negClosedFloor) x = 249999/50000 + 44139/5000*x -
        (10773/10000*x^2 + 2771/2500*x^3 + 4423/2000*x^4 + 1977/2500*x^5 + 21301/10000*x^6) := by
  simp only [negClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedFloor_mono : MonotoneOn (poly negClosedFloor) (Icc 0 1) := by
  refine poly_rises (fun x hx => ?_)
  rw [negClosedFloor_rate]
  have h2 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (2:ℕ) ≠ 0)
  have h3 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (3:ℕ) ≠ 0)
  have h4 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (4:ℕ) ≠ 0)
  have h5 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (5:ℕ) ≠ 0)
  have h6 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (6:ℕ) ≠ 0)
  linarith [hx.1, hx.2]

theorem negClosedFloor_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly negClosedFloor x := by
  have h := negClosedFloor_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly negClosedFloor 0 = 1 := by norm_num [negClosedFloor, poly]
  linarith

theorem negClosedRoof_mono : MonotoneOn (poly negClosedRoof) (Icc 0 1) :=
  (poly_up negClosedRoof (by norm_num [negClosedRoof])).1.mono Icc_subset_Ici_self

theorem negClosedRoof_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly negClosedRoof x := by
  have h := negClosedRoof_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly negClosedRoof 0 = 1 := by norm_num [negClosedRoof, poly]
  linarith

/-- When `Λ ≤ 0` and `k > 0`, the second derivative of the floor stays below the push bound
at no vacuum term. -/
theorem negClosedFloor_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope negClosedFloor)) x ≤ 9 + 18/5*(159/2000*1/3) +
        1/3*(9/25 - poly negClosedRoof x) := by
  have hP : MonotoneOn (fun x => 46077/5000 + poly negClosedFloorDown x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negClosedFloorDown (by norm_num [negClosedFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show 46077/5000 + poly negClosedFloorDown u ≤ 46077/5000 + poly negClosedFloorDown v
    linarith
  have hN : MonotoneOn (fun x => 44139/5000 + 1/3*poly negClosedRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := negClosedRoof_mono hu hv uv
    show 44139/5000 + 1/3*poly negClosedRoof u ≤ 44139/5000 + 1/3*poly negClosedRoof v
    linarith
  have m : Mesh (fun x => 46077/5000 + poly negClosedFloorDown x)
      (fun x => 44139/5000 + 1/3*poly negClosedRoof x) 0
      [1/32, 1/16, 3/32, 1/8, 3/16, 1/4, 3/8, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, negClosedFloorDown, negClosedRoof]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negClosedFloor_bend]
  linarith

/-- When `Λ ≤ 0` and `k > 0`, the second derivative of the floor stays below the push bound
at the largest vacuum term. -/
theorem negClosedFloor_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope negClosedFloor)) x ≤ 9 + 18/5*((-1499/10000)*(-1/30) + 159/2000*1/3) +
        (-1/30)*(2/3*poly negClosedRoof x^3 - 3/25) + 1/3*(9/25 - poly negClosedRoof x) := by
  have hP : MonotoneOn (fun x => 2309347/250000 + poly negClosedFloorDown x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negClosedFloorDown (by norm_num [negClosedFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show 2309347/250000 + poly negClosedFloorDown u ≤ 2309347/250000 + poly negClosedFloorDown v
    linarith
  have hN :
      MonotoneOn (fun x => 44139/5000 + 1/45*poly negClosedRoof x^3 + 1/3*poly negClosedRoof x)
      (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := negClosedRoof_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [negClosedRoof_one hu]) m0 3
    show 44139/5000 + 1/45*poly negClosedRoof u^3 + 1/3*poly negClosedRoof u ≤ 44139/5000 +
        1/45*poly negClosedRoof v^3 + 1/3*poly negClosedRoof v
    linarith
  have m : Mesh (fun x => 2309347/250000 + poly negClosedFloorDown x)
      (fun x => 44139/5000 + 1/45*poly negClosedRoof x^3 + 1/3*poly negClosedRoof x) 0
      [1/64, 1/32, 3/64, 1/16, 5/64, 3/32, 7/64, 1/8, 9/64, 5/32, 11/64, 3/16, 13/64, 7/32,
      15/64, 1/4, 17/64, 9/32, 19/64, 5/16, 21/64, 11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16,
      29/64, 15/32, 31/64, 1/2, 33/64, 17/32, 35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64,
      21/32, 43/64, 11/16, 45/64, 23/32, 47/64, 3/4, 49/64, 25/32, 51/64, 13/16, 53/64, 27/32,
      55/64, 7/8, 57/64, 29/32, 59/64, 15/16, 61/64, 31/32, 63/64, 1] := by
    norm_num [Mesh, poly, negClosedFloorDown, negClosedRoof]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negClosedFloor_bend]
  linarith

/-- When `Λ ≤ 0` and `k > 0`, the second derivative of the roof stays above the push bound
at no vacuum term. -/
theorem negClosedRoof_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*(483/5000*0) + 9/25*37222201/22500000000 + 0*(9/25 - poly negClosedFloor x) ≤
        poly (slope (slope negClosedRoof)) x := by
  have hP : MonotoneOn (fun x => poly negClosedRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negClosedRoofBend (by norm_num [negClosedRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly negClosedRoofBend u ≤ poly negClosedRoofBend v
    linarith
  have hN : MonotoneOn (fun _ : ℝ => (562537222201/62500000000 : ℝ)) (Icc 0 1) := monotoneOn_const
  have m : Mesh (fun x => poly negClosedRoofBend x)
      (fun _ => 562537222201/62500000000) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, negClosedRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negClosedRoof_bend]
  linarith

/-- When `Λ ≤ 0` and `k > 0`, the second derivative of the roof stays above the push bound
at the largest vacuum term. -/
theorem negClosedRoof_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*((-1271/5000)*(-1/30) + 483/5000*0) + 9/25*37222201/22500000000 +
        (-1/30)*(2/3*poly negClosedFloor x^3 - 3/25) + 0*(9/25 - poly negClosedFloor x) ≤
        poly (slope (slope negClosedRoof)) x := by
  have hP : MonotoneOn (fun x => poly negClosedRoofBend x + 1/45*poly negClosedFloor x^3)
      (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negClosedRoofBend (by norm_num [negClosedRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    have m0 := negClosedFloor_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [negClosedFloor_one hu]) m0 3
    show poly negClosedRoofBend u + 1/45*poly negClosedFloor u^3 ≤ poly negClosedRoofBend v +
        1/45*poly negClosedFloor v^3
    linarith
  have hN : MonotoneOn (fun _ : ℝ => (564693722201/62500000000 : ℝ)) (Icc 0 1) := monotoneOn_const
  have m : Mesh (fun x => poly negClosedRoofBend x + 1/45*poly negClosedFloor x^3)
      (fun _ => 564693722201/62500000000) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, negClosedFloor, negClosedRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negClosedRoof_bend]
  linarith

/-- The vacuum gap of the lower bracket when `Λ ≤ 0` and `k > 0`. -/
def negClosedLowVac : List ℝ :=
  [0, 0, (-1976267/20000000), (-12359209/450000000), 94513/225000, 42083563051/42187500000,
    3489761857280519/2373046875000000, 76044998433157/59062500000000, 308608478737/504000000000,
    5900304943/48384000000]

/-- The curvature gap of the lower bracket when `Λ ≤ 0` and `k > 0`. -/
def negClosedLowCurv : List ℝ :=
  [0, 0, 3442/78125, (-63044/1171875), (-94513/450000), (-1807/24000)]

theorem negClosedLowVac_zero : poly negClosedLowVac 0 = 0 ∧
    poly (slope negClosedLowVac) 0 = 0 ∧
    poly (slope (slope negClosedLowVac)) 0 = (-1976267/10000000) := by
  norm_num [negClosedLowVac, poly, slope, scaled]

theorem negClosedLowVac_bend (x : ℝ) : poly (slope (slope (slope negClosedLowVac))) x =
    2/3*poly negClosedRoof x^3 + (-20786403/25000000) := by
  simp only [negClosedLowVac, negClosedRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedLowCurv_zero : poly negClosedLowCurv 0 = 0 ∧
    poly (slope negClosedLowCurv) 0 = 0 ∧
    poly (slope (slope negClosedLowCurv)) 0 = 6884/78125 := by
  norm_num [negClosedLowCurv, poly, slope, scaled]

theorem negClosedLowCurv_bend (x : ℝ) : poly (slope (slope (slope negClosedLowCurv))) x =
    -poly negClosedRoof x + 264537/390625 := by
  simp only [negClosedLowCurv, negClosedRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedLowVac_third : 0 < poly negClosedLowVac (1/3) := by
  norm_num [negClosedLowVac, poly]

theorem negClosedLowCurv_third : poly negClosedLowCurv (1/3) < 0 := by
  norm_num [negClosedLowCurv, poly]

theorem negClosedLowVac_two : poly negClosedLowVac (2/3) ≤ 197/500 := by
  norm_num [negClosedLowVac, poly]

theorem negClosedLowCurv_two : (-6/125) ≤ poly negClosedLowCurv (2/3) := by
  norm_num [negClosedLowCurv, poly]

theorem negClosedLowVac_one : poly negClosedLowVac 1 ≤ 598/125 := by
  norm_num [negClosedLowVac, poly]

theorem negClosedLowCurv_one : (-37/125) ≤ poly negClosedLowCurv 1 := by
  norm_num [negClosedLowCurv, poly]

/-- The vacuum gap of the upper bracket when `Λ ≤ 0` and `k > 0`. -/
def negClosedHighVac : List ℝ :=
  [0, 0, (-388849/4000000), (-231253131903209/9000000000000000), 83333/200000,
    24511416667/25000000000, 3560245421361111/2500000000000000,
    3149026119894139/2625000000000000, 512821227022451/1050000000000000,
    (-3078397721807/787500000000000), (-874187649681913/9000000000000000),
    (-380799754125379/6187500000000000), (-134708547008177/4125000000000000),
    (-15134766326267/1072500000000000), (-1493372936651/910000000000000),
    28133620688959/10237500000000000, 1858779845189/1200000000000000,
    7958665673087/10200000000000000, 9444420432703/36720000000000000,
    14459340941/153000000000000, (-6816253637/190000000000000),
    (-185701920781/11970000000000000), (-4203852769/420000000000000),
    (-6102240491/2656500000000000), (-28177720507/18216000000000000)]

/-- The curvature gap of the upper bracket when `Λ ≤ 0` and `k > 0`. -/
def negClosedHighCurv : List ℝ :=
  [0, 0, 437727/10000000, (-100936610220413/1875000000000000), (-83333/400000), (-14713/200000),
    1197/400000, 2771/2100000, 4423/3360000, 659/2520000, 3043/7200000]

theorem negClosedHighVac_zero : poly negClosedHighVac 0 = 0 ∧
    poly (slope negClosedHighVac) 0 = 0 ∧
    poly (slope (slope negClosedHighVac)) 0 = (-388849/2000000) := by
  norm_num [negClosedHighVac, poly, slope, scaled]

theorem negClosedHighVac_bend (x : ℝ) : poly (slope (slope (slope negClosedHighVac))) x =
    2/3*poly negClosedFloor x^3 + (-410417710634403/500000000000000) := by
  simp only [negClosedHighVac, negClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedHighCurv_zero : poly negClosedHighCurv 0 = 0 ∧
    poly (slope negClosedHighCurv) 0 = 0 ∧
    poly (slope (slope negClosedHighCurv)) 0 = 437727/5000000 := by
  norm_num [negClosedHighCurv, poly, slope, scaled]

theorem negClosedHighCurv_bend (x : ℝ) : poly (slope (slope (slope negClosedHighCurv))) x =
    -poly negClosedFloor x + 211563389779587/312500000000000 := by
  simp only [negClosedHighCurv, negClosedFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negClosedHighVac_third : poly negClosedHighVac (1/3) < 0 := by
  norm_num [negClosedHighVac, poly]

theorem negClosedHighCurv_third : 0 < poly negClosedHighCurv (1/3) := by
  norm_num [negClosedHighCurv, poly]

theorem negClosedHighVac_two : 93/250 ≤ poly negClosedHighVac (2/3) := by
  norm_num [negClosedHighVac, poly]

theorem negClosedHighCurv_two : poly negClosedHighCurv (2/3) ≤ (-23/500) := by
  norm_num [negClosedHighCurv, poly]

theorem negClosedHighVac_one : 209/50 ≤ poly negClosedHighVac 1 := by
  norm_num [negClosedHighVac, poly]

theorem negClosedHighCurv_one : poly negClosedHighCurv 1 ≤ (-57/200) := by
  norm_num [negClosedHighCurv, poly]

namespace Bent
variable {X T a R w : ℝ → ℝ} {K L k b : ℝ}

/-- The launch rate when `Λ ≥ 0` and `k > 0`. -/
theorem posClosed_rates (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b)
    (Xs : X s = 1/3) (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : 0 ≤ L) (l₁ : L ≤ 1/30) (k₀ : 0 ≤ k) (k₁ : k ≤ 1/3) :
    5 + (-1271/5000)*L + 159/2000*k ≤ R 0 ∧ R 0 ≤ 5 + (-1499/10000)*L + 483/5000*k := by
  obtain ⟨r₁, r₂⟩ := U.crude hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have band := U.boot hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have up := U.launch_rate hs Xs Ts (ε := 1) (m := 0) bootFloorCube bootRoofLine
    bootFloorCube_zero.1 bootFloorCube_zero.2.1 bootFloorCube_zero.2.2
    bootRoofLine_zero.1 bootRoofLine_zero.2.1 bootRoofLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootFloorCube_bend, bootRoofLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonneg_left cF l₀, mul_le_mul_of_nonneg_left cR l₀,
        mul_le_mul_of_nonneg_left h₁ k₀, mul_le_mul_of_nonneg_left h₂ k₀])
  have dn := U.launch_rate hs Xs Ts (ε := -1) (m := 0) bootRoofCube bootFloorLine
    bootRoofCube_zero.1 bootRoofCube_zero.2.1 bootRoofCube_zero.2.2
    bootFloorLine_zero.1 bootFloorLine_zero.2.1 bootFloorLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootRoofCube_bend, bootFloorLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonneg_left cF l₀, mul_le_mul_of_nonneg_left cR l₀,
        mul_le_mul_of_nonneg_left h₁ k₀, mul_le_mul_of_nonneg_left h₂ k₀])
  rw [bootFloorCube_third, bootRoofLine_third] at up
  rw [bootRoofCube_third, bootFloorLine_third] at dn
  constructor
  · exact rate_lower (p := (-205897763/10628820000)) (q := 1841/291600) r₁ (by linarith)
      (mul_nonneg l₀ (by linarith)) (mul_nonneg k₀ (by linarith))
  · exact rate_upper (p := (-126406073/10628820000)) (q := 2147/291600) r₁ (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos l₀ (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos k₀ (by linarith))

/-- The brackets when `Λ ≥ 0` and `k > 0`: with the readings of the example, `T(t) - 20/9`
and `T(b) - 5` lie strictly between linear forms in `L` and `k`. -/
theorem posClosed (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc s b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (Xb : X b = 1)
    (l₀ : 0 ≤ L) (l₁ : L ≤ 1/30) (k₀ : 0 < k) (k₁ : k ≤ 1/3) :
    47/125*L + (-6/125)*k < T t - 20/9 ∧ T t - 20/9 < 399/1000*L + (-47/1000)*k ∧
      4423/1000*L + (-299/1000)*k < T b - 5 ∧ T b - 5 < 1017/200*L + (-36/125)*k := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have ht₀ : t ∈ Icc 0 b := ⟨hs.1.trans ht.1, ht.2⟩
  have hb₁ : b ∈ Icc s b := ⟨hs.2, le_rfl⟩
  have R₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  obtain ⟨lo, hi⟩ := U.posClosed_rates hs Xs Ts ht₀ Xt Tt l₀ l₁ k₀.le k₁
  have Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc (0:ℝ) 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  have hU₁ : -(11159/300000) ≤ (-1499/10000)*L + 483/5000*k := by linarith
  have hU₂ : (-1499/10000)*L + 483/5000*k ≤ 11159/300000 := by linarith
  have hu : ((-1499/10000)*L + 483/5000*k)^2 ≤ 124523281/90000000000 :=
    (sq_le_sq' hU₁ hU₂).trans (by norm_num)
  have B := U.between hb (β := posClosedFloor) (γ := posClosedRoof)
    (by norm_num [posClosedFloor, poly]) (by norm_num [posClosedRoof, poly])
    (by norm_num [posClosedFloor, poly, slope, scaled]; linarith)
    (by norm_num [posClosedRoof, poly, slope, scaled]; linarith)
    (fun y hy hβ hγ => by
      have hx := Xd y hy
      have f₁ := posClosedFloor_one hx
      have g₁ := posClosedRoof_one hx
      have cβ := pow_le_pow_left₀ (by linarith) hβ 3
      have cγ := pow_le_pow_left₀ (by linarith) hγ 3
      constructor
      · exact floor_push (cl := (-1271/5000)) (el := 159/2000) (Lc := 1/30) (kc := 1/3) (θ := 30*L)
          (m := poly posClosedFloor (X y)) (M := poly posClosedRoof (X y)) U.launch (by linarith)
          (mul_nonneg l₀ (sub_nonneg.mpr cβ)) (mul_nonneg k₀.le (sub_nonneg.mpr hγ)) (by linarith)
          (by linarith) (by ring) (by linarith [posClosedFloor_corner₀ hx])
          (by linarith [posClosedFloor_corner₁ hx])
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact roof_push (cu := (-1499/10000)) (eu := 483/5000) (u := 124523281/90000000000)
          (Lc := 1/30) (kc := 0) (θ := 30*L) (m := poly posClosedRoof (X y))
          (M := poly posClosedFloor (X y)) U.launch R₀.le (by linarith) hu
          (mul_nonpos_of_nonneg_of_nonpos l₀ (sub_nonpos.mpr cγ))
          (mul_nonpos_of_nonneg_of_nonpos k₀.le (sub_nonpos.mpr hβ)) (by linarith) (by linarith)
          (by ring) (by linarith [posClosedRoof_corner₀ hx])
          (by linarith [posClosedRoof_corner₁ hx])
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  obtain ⟨Fm, Gm, band⟩ := B
  have low := fun c (hc : c ∈ Icc s b) => U.track_at (ε := 1) hs hc Xs Ts
    (by norm_num [posClosedFloor, poly]) (by norm_num [posClosedRoof, poly])
    posClosedLowVac_zero.1 posClosedLowVac_zero.2.1 posClosedLowVac_zero.2.2 posClosedLowVac_bend
    posClosedLowCurv_zero.1 posClosedLowCurv_zero.2.1 posClosedLowCurv_zero.2.2
    posClosedLowCurv_bend
    (U.cubes_lower (c := 1*L) (by linarith) posClosedFloor_mono
      (by norm_num [posClosedFloor, poly]) Xd Fm (fun y hy => sub_nonneg.mpr (band y hy).1))
    (gap_upper (c := -(1*k)) (by linarith) Gm)
    (start_up U.launch (by norm_num) (by norm_num))
    (by linarith [mul_nonneg l₀ (neg_nonneg.mpr posClosedLowVac_third.le),
      mul_pos k₀ (neg_pos.mpr posClosedLowCurv_third)])
  have high := fun c (hc : c ∈ Icc s b) => U.track_at (ε := -1) hs hc Xs Ts
    (by norm_num [posClosedRoof, poly]) (by norm_num [posClosedFloor, poly])
    posClosedHighVac_zero.1 posClosedHighVac_zero.2.1 posClosedHighVac_zero.2.2
    posClosedHighVac_bend
    posClosedHighCurv_zero.1 posClosedHighCurv_zero.2.1 posClosedHighCurv_zero.2.2
    posClosedHighCurv_bend
    (U.cubes_upper (c := -1*L) (by linarith) Gm
      (fun y hy => sub_nonneg.mpr (band y hy).2))
    (gap_lower (c := -(-1*k)) (by linarith) Fm)
    (start_down R₀ U.launch (by linarith [mul_nonneg l₀ (by linarith : (0:ℝ) ≤ 1/30 - L)])
      (by linarith [mul_nonneg k₀.le (by linarith : (0:ℝ) ≤ 1/3 - k)]))
    (by linarith [mul_nonneg l₀ posClosedHighVac_third.le, mul_pos k₀ posClosedHighCurv_third])
  have l₂ := low t ht
  have l₃ := low b hb₁
  have h₂ := high t ht
  have h₃ := high b hb₁
  rw [Xt] at l₂ h₂
  rw [Xb] at l₃ h₃
  norm_num at l₂ l₃ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left posClosedLowVac_two l₀,
      mul_le_mul_of_nonneg_left posClosedLowCurv_two k₀.le]
  · linarith [mul_le_mul_of_nonneg_left posClosedHighVac_two l₀,
      mul_le_mul_of_nonneg_left posClosedHighCurv_two k₀.le]
  · linarith [mul_le_mul_of_nonneg_left posClosedLowVac_one l₀,
      mul_le_mul_of_nonneg_left posClosedLowCurv_one k₀.le]
  · linarith [mul_le_mul_of_nonneg_left posClosedHighVac_one l₀,
      mul_le_mul_of_nonneg_left posClosedHighCurv_one k₀.le]

/-- The launch rate when `Λ ≤ 0` and `k > 0`. -/
theorem negClosed_rates (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b)
    (Xs : X s = 1/3) (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 0) (k₀ : 0 ≤ k) (k₁ : k ≤ 1/3) :
    5 + (-1499/10000)*L + 159/2000*k ≤ R 0 ∧ R 0 ≤ 5 + (-1271/5000)*L + 483/5000*k := by
  obtain ⟨r₁, r₂⟩ := U.crude hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have band := U.boot hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have up := U.launch_rate hs Xs Ts (ε := 1) (m := 0) bootRoofCube bootRoofLine
    bootRoofCube_zero.1 bootRoofCube_zero.2.1 bootRoofCube_zero.2.2
    bootRoofLine_zero.1 bootRoofLine_zero.2.1 bootRoofLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootRoofCube_bend, bootRoofLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonpos_left cF l₁, mul_le_mul_of_nonpos_left cR l₁,
        mul_le_mul_of_nonneg_left h₁ k₀, mul_le_mul_of_nonneg_left h₂ k₀])
  have dn := U.launch_rate hs Xs Ts (ε := -1) (m := 0) bootFloorCube bootFloorLine
    bootFloorCube_zero.1 bootFloorCube_zero.2.1 bootFloorCube_zero.2.2
    bootFloorLine_zero.1 bootFloorLine_zero.2.1 bootFloorLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootFloorCube_bend, bootFloorLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonpos_left cF l₁, mul_le_mul_of_nonpos_left cR l₁,
        mul_le_mul_of_nonneg_left h₁ k₀, mul_le_mul_of_nonneg_left h₂ k₀])
  rw [bootRoofCube_third, bootRoofLine_third] at up
  rw [bootFloorCube_third, bootFloorLine_third] at dn
  constructor
  · exact rate_lower (p := (-126406073/10628820000)) (q := 1841/291600) r₁ (by linarith)
      (mul_nonneg_of_nonpos_of_nonpos l₁ (by linarith)) (mul_nonneg k₀ (by linarith))
  · exact rate_upper (p := (-205897763/10628820000)) (q := 2147/291600) r₁ (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg l₁ (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos k₀ (by linarith))

/-- The brackets when `Λ ≤ 0` and `k > 0`: with the readings of the example, `T(t) - 20/9`
and `T(b) - 5` lie strictly between linear forms in `L` and `k`. -/
theorem negClosed (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc s b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (Xb : X b = 1)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 0) (k₀ : 0 < k) (k₁ : k ≤ 1/3) :
    197/500*L + (-6/125)*k < T t - 20/9 ∧ T t - 20/9 < 93/250*L + (-23/500)*k ∧
      598/125*L + (-37/125)*k < T b - 5 ∧ T b - 5 < 209/50*L + (-57/200)*k := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have ht₀ : t ∈ Icc 0 b := ⟨hs.1.trans ht.1, ht.2⟩
  have hb₁ : b ∈ Icc s b := ⟨hs.2, le_rfl⟩
  have R₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  obtain ⟨lo, hi⟩ := U.negClosed_rates hs Xs Ts ht₀ Xt Tt l₀ l₁ k₀.le k₁
  have Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc (0:ℝ) 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  have hU₁ : -(6101/150000) ≤ (-1271/5000)*L + 483/5000*k := by linarith
  have hU₂ : (-1271/5000)*L + 483/5000*k ≤ 6101/150000 := by linarith
  have hu : ((-1271/5000)*L + 483/5000*k)^2 ≤ 37222201/22500000000 :=
    (sq_le_sq' hU₁ hU₂).trans (by norm_num)
  have B := U.between hb (β := negClosedFloor) (γ := negClosedRoof)
    (by norm_num [negClosedFloor, poly]) (by norm_num [negClosedRoof, poly])
    (by norm_num [negClosedFloor, poly, slope, scaled]; linarith)
    (by norm_num [negClosedRoof, poly, slope, scaled]; linarith)
    (fun y hy hβ hγ => by
      have hx := Xd y hy
      have f₁ := negClosedFloor_one hx
      have g₁ := negClosedRoof_one hx
      have cβ := pow_le_pow_left₀ (by linarith) hβ 3
      have cγ := pow_le_pow_left₀ (by linarith) hγ 3
      constructor
      · exact floor_push (cl := (-1499/10000)) (el := 159/2000) (Lc := (-1/30)) (kc := 1/3)
          (θ := -30*L) (m := poly negClosedRoof (X y)) (M := poly negClosedRoof (X y)) U.launch
          (by linarith) (mul_nonneg_of_nonpos_of_nonpos l₁ (sub_nonpos.mpr cγ))
          (mul_nonneg k₀.le (sub_nonneg.mpr hγ)) (by linarith) (by linarith) (by ring)
          (by linarith [negClosedFloor_corner₀ hx]) (by linarith [negClosedFloor_corner₁ hx])
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact roof_push (cu := (-1271/5000)) (eu := 483/5000) (u := 37222201/22500000000)
          (Lc := (-1/30)) (kc := 0) (θ := -30*L) (m := poly negClosedFloor (X y))
          (M := poly negClosedFloor (X y)) U.launch R₀.le (by linarith) hu
          (mul_nonpos_of_nonpos_of_nonneg l₁ (sub_nonneg.mpr cβ))
          (mul_nonpos_of_nonneg_of_nonpos k₀.le (sub_nonpos.mpr hβ)) (by linarith) (by linarith)
          (by ring) (by linarith [negClosedRoof_corner₀ hx])
          (by linarith [negClosedRoof_corner₁ hx])
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  obtain ⟨Fm, Gm, band⟩ := B
  have low := fun c (hc : c ∈ Icc s b) => U.track_at (ε := 1) hs hc Xs Ts
    (by norm_num [negClosedRoof, poly]) (by norm_num [negClosedRoof, poly])
    negClosedLowVac_zero.1 negClosedLowVac_zero.2.1 negClosedLowVac_zero.2.2 negClosedLowVac_bend
    negClosedLowCurv_zero.1 negClosedLowCurv_zero.2.1 negClosedLowCurv_zero.2.2
    negClosedLowCurv_bend
    (U.cubes_upper (c := 1*L) (by linarith) Gm
      (fun y hy => sub_nonneg.mpr (band y hy).2))
    (gap_upper (c := -(1*k)) (by linarith) Gm)
    (start_up U.launch (by norm_num) (by norm_num))
    (by linarith [mul_nonneg (neg_nonneg.mpr l₁) negClosedLowVac_third.le,
      mul_pos k₀ (neg_pos.mpr negClosedLowCurv_third)])
  have high := fun c (hc : c ∈ Icc s b) => U.track_at (ε := -1) hs hc Xs Ts
    (by norm_num [negClosedFloor, poly]) (by norm_num [negClosedFloor, poly])
    negClosedHighVac_zero.1 negClosedHighVac_zero.2.1 negClosedHighVac_zero.2.2
    negClosedHighVac_bend
    negClosedHighCurv_zero.1 negClosedHighCurv_zero.2.1 negClosedHighCurv_zero.2.2
    negClosedHighCurv_bend
    (U.cubes_lower (c := -1*L) (by linarith) negClosedFloor_mono
      (by norm_num [negClosedFloor, poly]) Xd Fm (fun y hy => sub_nonneg.mpr (band y hy).1))
    (gap_lower (c := -(-1*k)) (by linarith) Fm)
    (start_down R₀ U.launch
        (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ -L) (by linarith : (0:ℝ) ≤ L + 1/30)])
      (by linarith [mul_nonneg k₀.le (by linarith : (0:ℝ) ≤ 1/3 - k)]))
    (by linarith [mul_nonneg_of_nonpos_of_nonpos l₁ negClosedHighVac_third.le,
      mul_pos k₀ negClosedHighCurv_third])
  have l₂ := low t ht
  have l₃ := low b hb₁
  have h₂ := high t ht
  have h₃ := high b hb₁
  rw [Xt] at l₂ h₂
  rw [Xb] at l₃ h₃
  norm_num at l₂ l₃ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonpos_left negClosedLowVac_two l₁,
      mul_le_mul_of_nonneg_left negClosedLowCurv_two k₀.le]
  · linarith [mul_le_mul_of_nonpos_left negClosedHighVac_two l₁,
      mul_le_mul_of_nonneg_left negClosedHighCurv_two k₀.le]
  · linarith [mul_le_mul_of_nonpos_left negClosedLowVac_one l₁,
      mul_le_mul_of_nonneg_left negClosedLowCurv_one k₀.le]
  · linarith [mul_le_mul_of_nonpos_left negClosedHighVac_one l₁,
      mul_le_mul_of_nonneg_left negClosedHighCurv_one k₀.le]

end Bent

end
end Theory.EventGeometry.Feedback
