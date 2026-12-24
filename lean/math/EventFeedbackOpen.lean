import math.EventFeedbackBent

/-!
# Brackets in an open space

`EventFeedbackBent` sets up the barrier method with curvature. This file
carries it out when the curvature is negative, `-1/3 ≤ k < 0` in units of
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

/-! ## The quadrant `Λ ≥ 0` and `k < 0` -/

/-- The floor when `Λ ≥ 0` and `k < 0`. -/
def posOpenFloor : List ℝ :=
  [1, 92987/18750, 11207/2500, 1/500]

/-- The roof when `Λ ≥ 0` and `k < 0`. -/
def posOpenRoof : List ℝ :=
  [1, 250001/50000, 45873/10000, 3313/10000, 5287/10000, 0, 0, 636/625]

/-- The second derivative of `posOpenFloor`. -/
def posOpenFloorBend : List ℝ :=
  [11207/1250, 3/250]

/-- The second derivative of `posOpenRoof`. -/
def posOpenRoofBend : List ℝ :=
  [45873/5000, 9939/5000, 15861/2500, 0, 0, 26712/625]

theorem posOpenFloor_bend (x : ℝ) :
    poly (slope (slope posOpenFloor)) x = poly posOpenFloorBend x := by
  simp only [posOpenFloor, posOpenFloorBend, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenRoof_bend (x : ℝ) :
    poly (slope (slope posOpenRoof)) x = poly posOpenRoofBend x := by
  simp only [posOpenRoof, posOpenRoofBend, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenFloor_mono : MonotoneOn (poly posOpenFloor) (Icc 0 1) :=
  (poly_up posOpenFloor (by norm_num [posOpenFloor])).1.mono Icc_subset_Ici_self

theorem posOpenFloor_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly posOpenFloor x := by
  have h := posOpenFloor_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly posOpenFloor 0 = 1 := by norm_num [posOpenFloor, poly]
  linarith

theorem posOpenRoof_mono : MonotoneOn (poly posOpenRoof) (Icc 0 1) :=
  (poly_up posOpenRoof (by norm_num [posOpenRoof])).1.mono Icc_subset_Ici_self

theorem posOpenRoof_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly posOpenRoof x := by
  have h := posOpenRoof_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly posOpenRoof 0 = 1 := by norm_num [posOpenRoof, poly]
  linarith

/-- When `Λ ≥ 0` and `k < 0`, the second derivative of the floor stays below the push bound
at no vacuum term. -/
theorem posOpenFloor_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope posOpenFloor)) x ≤ 9 + 18/5*(483/5000*0) +
        0*(9/25 - poly posOpenFloor x) := by
  have hP : MonotoneOn (fun _ : ℝ => (9 : ℝ)) (Icc 0 1) := monotoneOn_const
  have hN : MonotoneOn (fun x => poly posOpenFloorBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posOpenFloorBend (by norm_num [posOpenFloorBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posOpenFloorBend u ≤ poly posOpenFloorBend v
    linarith
  have m : Mesh (fun _ => 9)
      (fun x => poly posOpenFloorBend x) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, posOpenFloorBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posOpenFloor_bend]
  linarith

/-- When `Λ ≥ 0` and `k < 0`, the second derivative of the floor stays below the push bound
at the largest vacuum term. -/
theorem posOpenFloor_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope posOpenFloor)) x ≤ 9 + 18/5*((-1271/5000)*1/30 + 483/5000*0) +
        1/30*(2/3*poly posOpenFloor x^3 - 3/25) + 0*(9/25 - poly posOpenFloor x) := by
  have hP : MonotoneOn (fun x => 1120687/125000 + 1/45*poly posOpenFloor x^3) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posOpenFloor_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [posOpenFloor_one hu]) m0 3
    show 1120687/125000 + 1/45*poly posOpenFloor u^3 ≤ 1120687/125000 + 1/45*poly posOpenFloor v^3
    linarith
  have hN : MonotoneOn (fun x => poly posOpenFloorBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posOpenFloorBend (by norm_num [posOpenFloorBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posOpenFloorBend u ≤ poly posOpenFloorBend v
    linarith
  have m : Mesh (fun x => 1120687/125000 + 1/45*poly posOpenFloor x^3)
      (fun x => poly posOpenFloorBend x) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, posOpenFloor, posOpenFloorBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posOpenFloor_bend]
  linarith

/-- When `Λ ≥ 0` and `k < 0`, the second derivative of the roof stays above the push bound
at no vacuum term. -/
theorem posOpenRoof_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*(159/2000*(-1/3)) + 9/25*89283601/90000000000 + (-1/3)*(9/25 - poly posOpenRoof x) ≤
        poly (slope (slope posOpenRoof)) x := by
  have hP : MonotoneOn (fun x => poly posOpenRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posOpenRoofBend (by norm_num [posOpenRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posOpenRoofBend u ≤ poly posOpenRoofBend v
    linarith
  have hN : MonotoneOn (fun x => 2196239283601/250000000000 + 1/3*poly posOpenRoof x)
      (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posOpenRoof_mono hu hv uv
    show 2196239283601/250000000000 + 1/3*poly posOpenRoof u ≤ 2196239283601/250000000000 +
        1/3*poly posOpenRoof v
    linarith
  have m : Mesh (fun x => poly posOpenRoofBend x)
      (fun x => 2196239283601/250000000000 + 1/3*poly posOpenRoof x) 0
      [1/32, 1/16, 3/32, 1/8, 3/16, 1/4, 3/8, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, posOpenRoof, posOpenRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posOpenRoof_bend]
  linarith

/-- When `Λ ≥ 0` and `k < 0`, the second derivative of the roof stays above the push bound
at the largest vacuum term. -/
theorem posOpenRoof_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*((-1499/10000)*1/30 + 159/2000*(-1/3)) + 9/25*89283601/90000000000 +
        1/30*(2/3*poly posOpenRoof x^3 - 3/25) + (-1/3)*(9/25 - poly posOpenRoof x) ≤
        poly (slope (slope posOpenRoof)) x := by
  have hP : MonotoneOn (fun x => poly posOpenRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up posOpenRoofBend (by norm_num [posOpenRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly posOpenRoofBend u ≤ poly posOpenRoofBend v
    linarith
  have hN :
      MonotoneOn (fun x => 2190742283601/250000000000 + 1/45*poly posOpenRoof x^3 +
      1/3*poly posOpenRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := posOpenRoof_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [posOpenRoof_one hu]) m0 3
    show 2190742283601/250000000000 + 1/45*poly posOpenRoof u^3 + 1/3*poly posOpenRoof u ≤
        2190742283601/250000000000 + 1/45*poly posOpenRoof v^3 + 1/3*poly posOpenRoof v
    linarith
  have m : Mesh (fun x => poly posOpenRoofBend x)
      (fun x => 2190742283601/250000000000 + 1/45*poly posOpenRoof x^3 + 1/3*poly posOpenRoof x) 0
      [1/64, 1/32, 3/64, 1/16, 5/64, 3/32, 7/64, 1/8, 9/64, 5/32, 11/64, 3/16, 13/64, 7/32,
      15/64, 1/4, 17/64, 9/32, 19/64, 5/16, 21/64, 11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16,
      29/64, 15/32, 31/64, 1/2, 33/64, 17/32, 35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64,
      21/32, 11/16, 23/32, 3/4, 25/32, 13/16, 27/32, 7/8, 29/32, 59/64, 15/16, 61/64, 31/32,
      63/64, 1] := by
    norm_num [Mesh, poly, posOpenRoof, posOpenRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [posOpenRoof_bend]
  linarith

/-- The vacuum gap of the lower bracket when `Λ ≥ 0` and `k < 0`. -/
def posOpenLowVac : List ℝ :=
  [0, 0, (-1938307/20000000), (-11334289/450000000), 92987/225000, 1277820818/1318359375,
    1683335641398803/1186523437500000, 28645434580277/23071289062500,
    35060219695727/59062500000000, 470577498493/3937500000000, 376976521/3375000000000,
    11207/309375000000, 1/247500000000]

/-- The curvature gap of the lower bracket when `Λ ≥ 0` and `k < 0`. -/
def posOpenLowCurv : List ℝ :=
  [0, 0, 218867/5000000, (-2030197/37500000), (-92987/450000), (-11207/150000), (-1/60000)]

theorem posOpenLowVac_zero : poly posOpenLowVac 0 = 0 ∧
    poly (slope posOpenLowVac) 0 = 0 ∧
    poly (slope (slope posOpenLowVac)) 0 = (-1938307/10000000) := by
  norm_num [posOpenLowVac, poly, slope, scaled]

theorem posOpenLowVac_bend (x : ℝ) : poly (slope (slope (slope posOpenLowVac))) x =
    2/3*poly posOpenFloor x^3 + (-20444763/25000000) := by
  simp only [posOpenLowVac, posOpenFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenLowCurv_zero : poly posOpenLowCurv 0 = 0 ∧
    poly (slope posOpenLowCurv) 0 = 0 ∧
    poly (slope (slope posOpenLowCurv)) 0 = 218867/2500000 := by
  norm_num [posOpenLowCurv, poly, slope, scaled]

theorem posOpenLowCurv_bend (x : ℝ) : poly (slope (slope (slope posOpenLowCurv))) x =
    -poly posOpenFloor x + 4219803/6250000 := by
  simp only [posOpenLowCurv, posOpenFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenLowVac_third : poly posOpenLowVac (1/3) < 0 := by
  norm_num [posOpenLowVac, poly]

theorem posOpenLowCurv_third : 0 < poly posOpenLowCurv (1/3) := by
  norm_num [posOpenLowCurv, poly]

theorem posOpenLowVac_two : 191/500 ≤ poly posOpenLowVac (2/3) := by
  norm_num [posOpenLowVac, poly]

theorem posOpenLowCurv_two : poly posOpenLowCurv (2/3) ≤ (-47/1000) := by
  norm_num [posOpenLowCurv, poly]

theorem posOpenLowVac_one : 4633/1000 ≤ poly posOpenLowVac 1 := by
  norm_num [posOpenLowVac, poly]

theorem posOpenLowCurv_one : poly posOpenLowCurv 1 ≤ (-291/1000) := by
  norm_num [posOpenLowCurv, poly]

/-- The vacuum gap of the upper bracket when `Λ ≥ 0` and `k < 0`. -/
def posOpenHighVac : List ℝ :=
  [0, 0, (-1970407/20000000), (-6065551966289159/225000000000000000), 250001/600000,
    73968750001/75000000000, 32951868810250001/22500000000000000,
    1163070433365291/875000000000000, 507608998768993/700000000000000,
    58529557790759/225000000000000, 13808967383663/150000000000000,
    19863549243577/412500000000000, 1417238590508969/24750000000000000,
    30434438907937/536250000000000, 129768112342181/5460000000000000,
    127835626252307/20475000000000000, 26289964763/8750000000000, 3624979043/5312500000000,
    142239917113/63750000000000, 128857257/78857421875, 9306217/92773437500,
    44553549/324707031250, 0, 0, 3573048/61767578125]

/-- The curvature gap of the upper bracket when `Λ ≥ 0` and `k < 0`. -/
def posOpenHighCurv : List ℝ :=
  [0, 0, 440597/10000000, (-101448052149227/1875000000000000), (-250001/1200000),
    (-15291/200000), (-3313/1200000), (-5287/2100000), 0, 0, (-53/37500)]

theorem posOpenHighVac_zero : poly posOpenHighVac 0 = 0 ∧
    poly (slope posOpenHighVac) 0 = 0 ∧
    poly (slope (slope posOpenHighVac)) 0 = (-1970407/10000000) := by
  norm_num [posOpenHighVac, poly, slope, scaled]

theorem posOpenHighVac_bend (x : ℝ) : poly (slope (slope (slope posOpenHighVac))) x =
    2/3*poly posOpenRoof x^3 + (-10355183988763053/12500000000000000) := by
  simp only [posOpenHighVac, posOpenRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenHighCurv_zero : poly posOpenHighCurv 0 = 0 ∧
    poly (slope posOpenHighCurv) 0 = 0 ∧
    poly (slope (slope posOpenHighCurv)) 0 = 440597/5000000 := by
  norm_num [posOpenHighCurv, poly, slope, scaled]

theorem posOpenHighCurv_bend (x : ℝ) : poly (slope (slope (slope posOpenHighCurv))) x =
    -poly posOpenRoof x + 211051947850773/312500000000000 := by
  simp only [posOpenHighCurv, posOpenRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posOpenHighVac_third : 0 < poly posOpenHighVac (1/3) := by
  norm_num [posOpenHighVac, poly]

theorem posOpenHighCurv_third : poly posOpenHighCurv (1/3) < 0 := by
  norm_num [posOpenHighCurv, poly]

theorem posOpenHighVac_two : poly posOpenHighVac (2/3) ≤ 81/200 := by
  norm_num [posOpenHighVac, poly]

theorem posOpenHighCurv_two : (-49/1000) ≤ poly posOpenHighCurv (2/3) := by
  norm_num [posOpenHighCurv, poly]

theorem posOpenHighVac_one : poly posOpenHighVac 1 ≤ 5349/1000 := by
  norm_num [posOpenHighVac, poly]

theorem posOpenHighCurv_one : (-151/500) ≤ poly posOpenHighCurv 1 := by
  norm_num [posOpenHighCurv, poly]

/-! ## The quadrant `Λ ≤ 0` and `k < 0` -/

/-- The floor when `Λ ≤ 0` and `k < 0`. -/
def negOpenFloor : List ℝ :=
  [1, 248389/50000, 22431/5000, (-343/5000), (-31/200), (-4847/10000), 0, (-4701/10000)]

/-- The roof when `Λ ≤ 0` and `k < 0`. -/
def negOpenRoof : List ℝ :=
  [1, 375637/75000, 22949/5000, 683/2500, 57/400, 0, 0, 1/1000]

/-- The second derivative of `negOpenFloor` is `22431/2500` minus this. -/
def negOpenFloorDown : List ℝ :=
  [0, 1029/2500, 93/50, 4847/500, 0, 98721/5000]

/-- The second derivative of `negOpenRoof`. -/
def negOpenRoofBend : List ℝ :=
  [22949/2500, 2049/1250, 171/100, 0, 0, 21/500]

theorem negOpenFloor_bend (x : ℝ) :
    poly (slope (slope negOpenFloor)) x = 22431/2500 - poly negOpenFloorDown x := by
  simp only [negOpenFloor, negOpenFloorDown, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenRoof_bend (x : ℝ) :
    poly (slope (slope negOpenRoof)) x = poly negOpenRoofBend x := by
  simp only [negOpenRoof, negOpenRoofBend, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenFloor_rate (x : ℝ) :
    poly (slope negOpenFloor) x = 248389/50000 + 22431/2500*x -
        (1029/5000*x^2 + 31/50*x^3 + 4847/2000*x^4 + 32907/10000*x^6) := by
  simp only [negOpenFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenFloor_mono : MonotoneOn (poly negOpenFloor) (Icc 0 1) := by
  refine poly_rises (fun x hx => ?_)
  rw [negOpenFloor_rate]
  have h2 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (2:ℕ) ≠ 0)
  have h3 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (3:ℕ) ≠ 0)
  have h4 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (4:ℕ) ≠ 0)
  have h6 := pow_le_of_le_one hx.1.le hx.2.le (by norm_num : (6:ℕ) ≠ 0)
  linarith [hx.1, hx.2]

theorem negOpenFloor_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly negOpenFloor x := by
  have h := negOpenFloor_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly negOpenFloor 0 = 1 := by norm_num [negOpenFloor, poly]
  linarith

theorem negOpenRoof_mono : MonotoneOn (poly negOpenRoof) (Icc 0 1) :=
  (poly_up negOpenRoof (by norm_num [negOpenRoof])).1.mono Icc_subset_Ici_self

theorem negOpenRoof_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ poly negOpenRoof x := by
  have h := negOpenRoof_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have e : poly negOpenRoof 0 = 1 := by norm_num [negOpenRoof, poly]
  linarith

/-- When `Λ ≤ 0` and `k < 0`, the second derivative of the floor stays below the push bound
at no vacuum term. -/
theorem negOpenFloor_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope negOpenFloor)) x ≤ 9 + 18/5*(483/5000*0) +
        0*(9/25 - poly negOpenFloor x) := by
  have hP : MonotoneOn (fun x => 9 + poly negOpenFloorDown x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negOpenFloorDown (by norm_num [negOpenFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show 9 + poly negOpenFloorDown u ≤ 9 + poly negOpenFloorDown v
    linarith
  have hN : MonotoneOn (fun _ : ℝ => (22431/2500 : ℝ)) (Icc 0 1) := monotoneOn_const
  have m : Mesh (fun x => 9 + poly negOpenFloorDown x)
      (fun _ => 22431/2500) 0
      [1/4, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, negOpenFloorDown]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negOpenFloor_bend]
  linarith

/-- When `Λ ≤ 0` and `k < 0`, the second derivative of the floor stays below the push bound
at the largest vacuum term. -/
theorem negOpenFloor_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    poly (slope (slope negOpenFloor)) x ≤ 9 + 18/5*((-1499/10000)*(-1/30) + 483/5000*0) +
        (-1/30)*(2/3*poly negOpenRoof x^3 - 3/25) + 0*(9/25 - poly negOpenFloor x) := by
  have hP : MonotoneOn (fun x => 2255497/250000 + poly negOpenFloorDown x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negOpenFloorDown (by norm_num [negOpenFloorDown])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show 2255497/250000 + poly negOpenFloorDown u ≤ 2255497/250000 + poly negOpenFloorDown v
    linarith
  have hN : MonotoneOn (fun x => 22431/2500 + 1/45*poly negOpenRoof x^3) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := negOpenRoof_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [negOpenRoof_one hu]) m0 3
    show 22431/2500 + 1/45*poly negOpenRoof u^3 ≤ 22431/2500 + 1/45*poly negOpenRoof v^3
    linarith
  have m : Mesh (fun x => 2255497/250000 + poly negOpenFloorDown x)
      (fun x => 22431/2500 + 1/45*poly negOpenRoof x^3) 0
      [1/32, 1/16, 3/32, 1/8, 9/64, 5/32, 11/64, 3/16, 13/64, 7/32, 15/64, 1/4, 17/64, 9/32,
      19/64, 5/16, 21/64, 11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16, 29/64, 15/32, 31/64,
      1/2, 33/64, 17/32, 35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64, 21/32, 43/64, 11/16,
      45/64, 23/32, 47/64, 3/4, 49/64, 25/32, 51/64, 13/16, 53/64, 27/32, 55/64, 7/8, 57/64,
      29/32, 59/64, 15/16, 61/64, 31/32, 63/64, 1] := by
    norm_num [Mesh, poly, negOpenFloorDown, negOpenRoof]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negOpenFloor_bend]
  linarith

/-- When `Λ ≤ 0` and `k < 0`, the second derivative of the roof stays above the push bound
at no vacuum term. -/
theorem negOpenRoof_corner₀ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*(159/2000*(-1/3)) + 9/25*6880129/5625000000 + (-1/3)*(9/25 - poly negOpenRoof x) ≤
        poly (slope (slope negOpenRoof)) x := by
  have hP : MonotoneOn (fun x => poly negOpenRoofBend x) (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negOpenRoofBend (by norm_num [negOpenRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    show poly negOpenRoofBend u ≤ poly negOpenRoofBend v
    linarith
  have hN : MonotoneOn (fun x => 137266255129/15625000000 + 1/3*poly negOpenRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := negOpenRoof_mono hu hv uv
    show 137266255129/15625000000 + 1/3*poly negOpenRoof u ≤ 137266255129/15625000000 +
        1/3*poly negOpenRoof v
    linarith
  have m : Mesh (fun x => poly negOpenRoofBend x)
      (fun x => 137266255129/15625000000 + 1/3*poly negOpenRoof x) 0
      [1/32, 1/16, 3/32, 7/64, 1/8, 9/64, 5/32, 11/64, 3/16, 13/64, 7/32, 15/64, 1/4, 17/64,
      9/32, 19/64, 5/16, 21/64, 11/32, 23/64, 3/8, 25/64, 13/32, 27/64, 7/16, 29/64, 15/32,
      31/64, 1/2, 33/64, 17/32, 35/64, 9/16, 37/64, 19/32, 39/64, 5/8, 41/64, 21/32, 43/64,
      11/16, 45/64, 23/32, 47/64, 3/4, 49/64, 25/32, 51/64, 13/16, 53/64, 27/32, 55/64, 7/8,
      57/64, 29/32, 59/64, 15/16, 61/64, 31/32, 63/64, 1] := by
    norm_num [Mesh, poly, negOpenRoof, negOpenRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negOpenRoof_bend]
  linarith

/-- When `Λ ≤ 0` and `k < 0`, the second derivative of the roof stays above the push bound
at the largest vacuum term. -/
theorem negOpenRoof_corner₁ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    9 + 18/5*((-1271/5000)*(-1/30) + 159/2000*(-1/3)) + 9/25*6880129/5625000000 +
        (-1/30)*(2/3*poly negOpenFloor x^3 - 3/25) + (-1/3)*(9/25 - poly negOpenRoof x) ≤
        poly (slope (slope negOpenRoof)) x := by
  have hP : MonotoneOn (fun x => poly negOpenRoofBend x + 1/45*poly negOpenFloor x^3)
      (Icc 0 1) := by
    intro u hu v hv uv
    have p0 := (poly_up negOpenRoofBend (by norm_num [negOpenRoofBend])).1
      (Set.mem_Ici.mpr hu.1) (Set.mem_Ici.mpr hv.1) uv
    have m0 := negOpenFloor_mono hu hv uv
    have c0 := pow_le_pow_left₀ (by linarith [negOpenFloor_one hu]) m0 3
    show poly negOpenRoofBend u + 1/45*poly negOpenFloor u^3 ≤ poly negOpenRoofBend v +
        1/45*poly negOpenFloor v^3
    linarith
  have hN : MonotoneOn (fun x => 137805380129/15625000000 + 1/3*poly negOpenRoof x) (Icc 0 1) := by
    intro u hu v hv uv
    have m0 := negOpenRoof_mono hu hv uv
    show 137805380129/15625000000 + 1/3*poly negOpenRoof u ≤ 137805380129/15625000000 +
        1/3*poly negOpenRoof v
    linarith
  have m : Mesh (fun x => poly negOpenRoofBend x + 1/45*poly negOpenFloor x^3)
      (fun x => 137805380129/15625000000 + 1/3*poly negOpenRoof x) 0
      [1/64, 1/32, 1/16, 3/32, 1/8, 5/32, 3/16, 1/4, 3/8, 1/2, 3/4, 1] := by
    norm_num [Mesh, poly, negOpenFloor, negOpenRoof, negOpenRoofBend]
  have h := Mesh.holds_on hP hN _ 0 le_rfl (by norm_num [Mesh.last]) m x
  simp only [Mesh.last] at h
  have k := h hx
  rw [negOpenRoof_bend]
  linarith

/-- The vacuum gap of the lower bracket when `Λ ≤ 0` and `k < 0`. -/
def negOpenLowVac : List ℝ :=
  [0, 0, (-1971583/20000000), (-12232741/450000000), 375637/900000, 166920780769/168750000000,
    111537666086349853/75937500000000000, 3911640831667781/2953125000000000,
    3270902451103009/4725000000000000, 6909438587651/35000000000000,
    23924185374487/675000000000000, 2823608823179/371250000000000,
    1023006245201/1350000000000000, 225539911279/1287000000000000, 3175239889/117000000000000,
    326655613/91000000000000, 34568281/42000000000000, 39431/1020000000000,
    7594423/734400000000000, 22949/14535000000000, 683/8550000000000, 1/28000000000, 0, 0,
    1/18216000000000]

/-- The curvature gap of the lower bracket when `Λ ≤ 0` and `k < 0`. -/
def negOpenLowCurv : List ℝ :=
  [0, 0, 875881/20000000, (-8117071/150000000), (-248389/1200000), (-7477/100000), 343/600000,
    31/42000, 4847/3360000, 0, 1567/2400000]

theorem negOpenLowVac_zero : poly negOpenLowVac 0 = 0 ∧
    poly (slope negOpenLowVac) 0 = 0 ∧
    poly (slope (slope negOpenLowVac)) 0 = (-1971583/10000000) := by
  norm_num [negOpenLowVac, poly, slope, scaled]

theorem negOpenLowVac_bend (x : ℝ) : poly (slope (slope (slope negOpenLowVac))) x =
    2/3*poly negOpenRoof x^3 + (-20744247/25000000) := by
  simp only [negOpenLowVac, negOpenRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenLowCurv_zero : poly negOpenLowCurv 0 = 0 ∧
    poly (slope negOpenLowCurv) 0 = 0 ∧
    poly (slope (slope negOpenLowCurv)) 0 = 875881/10000000 := by
  norm_num [negOpenLowCurv, poly, slope, scaled]

theorem negOpenLowCurv_bend (x : ℝ) : poly (slope (slope (slope negOpenLowCurv))) x =
    -poly negOpenFloor x + 16882929/25000000 := by
  simp only [negOpenLowCurv, negOpenFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenLowVac_third : 0 < poly negOpenLowVac (1/3) := by
  norm_num [negOpenLowVac, poly]

theorem negOpenLowCurv_third : 0 < poly negOpenLowCurv (1/3) := by
  norm_num [negOpenLowCurv, poly]

theorem negOpenLowVac_two : poly negOpenLowVac (2/3) ≤ 401/1000 := by
  norm_num [negOpenLowVac, poly]

theorem negOpenLowCurv_two : poly negOpenLowCurv (2/3) ≤ (-47/1000) := by
  norm_num [negOpenLowCurv, poly]

theorem negOpenLowVac_one : poly negOpenLowVac 1 ≤ 626/125 := by
  norm_num [negOpenLowVac, poly]

theorem negOpenLowCurv_one : poly negOpenLowCurv 1 ≤ (-36/125) := by
  norm_num [negOpenLowCurv, poly]

/-- The vacuum gap of the upper bracket when `Λ ≤ 0` and `k < 0`. -/
def negOpenHighVac : List ℝ :=
  [0, 0, (-1939759/20000000), (-5720610484802729/225000000000000000), 248389/600000,
    72912595321/75000000000, 32013995786687869/22500000000000000,
    1625045182945351/1312500000000000, 398534608551729/700000000000000,
    14176418871679/210000000000000, (-625641370705267/9000000000000000),
    (-36471802338883/618750000000000), (-1865943692505923/49500000000000000),
    (-1015753204151/44687500000000), (-2753012265067/420000000000000),
    3767154827003/2047500000000000, 128915013793/75000000000000, 1109505221639/1020000000000000,
    3815009654273/9180000000000000, 153464585327/484500000000000, (-8373513653/228000000000000),
    (-228360477/26600000000000), (-35705265549/1540000000000000), 0,
    (-11543253789/2024000000000000)]

/-- The curvature gap of the upper bracket when `Λ ≤ 0` and `k < 0`. -/
def negOpenHighCurv : List ℝ :=
  [0, 0, 881581/20000000, (-405620105178683/7500000000000000), (-375637/1800000),
    (-22949/300000), (-683/300000), (-19/28000), 0, 0, (-1/720000)]

theorem negOpenHighVac_zero : poly negOpenHighVac 0 = 0 ∧
    poly (slope negOpenHighVac) 0 = 0 ∧
    poly (slope (slope negOpenHighVac)) 0 = (-1939759/10000000) := by
  norm_num [negOpenHighVac, poly, slope, scaled]

theorem negOpenHighVac_bend (x : ℝ) : poly (slope (slope (slope negOpenHighVac))) x =
    2/3*poly negOpenFloor x^3 + (-10240203494934243/12500000000000000) := by
  simp only [negOpenHighVac, negOpenFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenHighCurv_zero : poly negOpenHighCurv 0 = 0 ∧
    poly (slope negOpenHighCurv) 0 = 0 ∧
    poly (slope (slope negOpenHighCurv)) 0 = 881581/10000000 := by
  norm_num [negOpenHighCurv, poly, slope, scaled]

theorem negOpenHighCurv_bend (x : ℝ) : poly (slope (slope (slope negOpenHighCurv))) x =
    -poly negOpenRoof x + 844379894821317/1250000000000000 := by
  simp only [negOpenHighCurv, negOpenRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negOpenHighVac_third : poly negOpenHighVac (1/3) < 0 := by
  norm_num [negOpenHighVac, poly]

theorem negOpenHighCurv_third : poly negOpenHighCurv (1/3) < 0 := by
  norm_num [negOpenHighCurv, poly]

theorem negOpenHighVac_two : 189/500 ≤ poly negOpenHighVac (2/3) := by
  norm_num [negOpenHighVac, poly]

theorem negOpenHighCurv_two : (-6/125) ≤ poly negOpenHighCurv (2/3) := by
  norm_num [negOpenHighCurv, poly]

theorem negOpenHighVac_one : 4371/1000 ≤ poly negOpenHighVac 1 := by
  norm_num [negOpenHighVac, poly]

theorem negOpenHighCurv_one : (-299/1000) ≤ poly negOpenHighCurv 1 := by
  norm_num [negOpenHighCurv, poly]

namespace Bent
variable {X T a R w : ℝ → ℝ} {K L k b : ℝ}

/-- The launch rate when `Λ ≥ 0` and `k < 0`. -/
theorem posOpen_rates (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b)
    (Xs : X s = 1/3) (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : 0 ≤ L) (l₁ : L ≤ 1/30) (k₀ : -1/3 ≤ k) (k₁ : k ≤ 0) :
    5 + (-1271/5000)*L + 483/5000*k ≤ R 0 ∧ R 0 ≤ 5 + (-1499/10000)*L + 159/2000*k := by
  obtain ⟨r₁, r₂⟩ := U.crude hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have band := U.boot hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have up := U.launch_rate hs Xs Ts (ε := 1) (m := 0) bootFloorCube bootFloorLine
    bootFloorCube_zero.1 bootFloorCube_zero.2.1 bootFloorCube_zero.2.2
    bootFloorLine_zero.1 bootFloorLine_zero.2.1 bootFloorLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootFloorCube_bend, bootFloorLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonneg_left cF l₀, mul_le_mul_of_nonneg_left cR l₀,
        mul_le_mul_of_nonpos_left h₁ k₁, mul_le_mul_of_nonpos_left h₂ k₁])
  have dn := U.launch_rate hs Xs Ts (ε := -1) (m := 0) bootRoofCube bootRoofLine
    bootRoofCube_zero.1 bootRoofCube_zero.2.1 bootRoofCube_zero.2.2
    bootRoofLine_zero.1 bootRoofLine_zero.2.1 bootRoofLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootRoofCube_bend, bootRoofLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonneg_left cF l₀, mul_le_mul_of_nonneg_left cR l₀,
        mul_le_mul_of_nonpos_left h₁ k₁, mul_le_mul_of_nonpos_left h₂ k₁])
  rw [bootFloorCube_third, bootFloorLine_third] at up
  rw [bootRoofCube_third, bootRoofLine_third] at dn
  constructor
  · exact rate_lower (p := (-205897763/10628820000)) (q := 2147/291600) r₁ (by linarith)
      (mul_nonneg l₀ (by linarith)) (mul_nonneg_of_nonpos_of_nonpos k₁ (by linarith))
  · exact rate_upper (p := (-126406073/10628820000)) (q := 1841/291600) r₁ (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos l₀ (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg k₁ (by linarith))

/-- The brackets when `Λ ≥ 0` and `k < 0`: with the readings of the example, `T(t) - 20/9`
and `T(b) - 5` lie strictly between linear forms in `L` and `k`. -/
theorem posOpen (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc s b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (Xb : X b = 1)
    (l₀ : 0 ≤ L) (l₁ : L ≤ 1/30) (k₀ : -1/3 ≤ k) (k₁ : k < 0) :
    191/500*L + (-47/1000)*k < T t - 20/9 ∧ T t - 20/9 < 81/200*L + (-49/1000)*k ∧
      4633/1000*L + (-291/1000)*k < T b - 5 ∧ T b - 5 < 5349/1000*L + (-151/500)*k := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have ht₀ : t ∈ Icc 0 b := ⟨hs.1.trans ht.1, ht.2⟩
  have hb₁ : b ∈ Icc s b := ⟨hs.2, le_rfl⟩
  have R₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  obtain ⟨lo, hi⟩ := U.posOpen_rates hs Xs Ts ht₀ Xt Tt l₀ l₁ k₀ k₁.le
  have Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc (0:ℝ) 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  have hU₁ : -(9449/300000) ≤ (-1499/10000)*L + 159/2000*k := by linarith
  have hU₂ : (-1499/10000)*L + 159/2000*k ≤ 9449/300000 := by linarith
  have hu : ((-1499/10000)*L + 159/2000*k)^2 ≤ 89283601/90000000000 :=
    (sq_le_sq' hU₁ hU₂).trans (by norm_num)
  have B := U.between hb (β := posOpenFloor) (γ := posOpenRoof)
    (by norm_num [posOpenFloor, poly]) (by norm_num [posOpenRoof, poly])
    (by norm_num [posOpenFloor, poly, slope, scaled]; linarith)
    (by norm_num [posOpenRoof, poly, slope, scaled]; linarith)
    (fun y hy hβ hγ => by
      have hx := Xd y hy
      have f₁ := posOpenFloor_one hx
      have g₁ := posOpenRoof_one hx
      have cβ := pow_le_pow_left₀ (by linarith) hβ 3
      have cγ := pow_le_pow_left₀ (by linarith) hγ 3
      constructor
      · exact floor_push (cl := (-1271/5000)) (el := 483/5000) (Lc := 1/30) (kc := 0) (θ := 30*L)
          (m := poly posOpenFloor (X y)) (M := poly posOpenFloor (X y)) U.launch (by linarith)
          (mul_nonneg l₀ (sub_nonneg.mpr cβ))
          (mul_nonneg_of_nonpos_of_nonpos k₁.le (sub_nonpos.mpr hβ)) (by linarith) (by linarith)
          (by ring) (by linarith [posOpenFloor_corner₀ hx]) (by linarith [posOpenFloor_corner₁ hx])
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact roof_push (cu := (-1499/10000)) (eu := 159/2000) (u := 89283601/90000000000)
          (Lc := 1/30) (kc := (-1/3)) (θ := 30*L) (m := poly posOpenRoof (X y))
          (M := poly posOpenRoof (X y)) U.launch R₀.le (by linarith) hu
          (mul_nonpos_of_nonneg_of_nonpos l₀ (sub_nonpos.mpr cγ))
          (mul_nonpos_of_nonpos_of_nonneg k₁.le (sub_nonneg.mpr hγ)) (by linarith) (by linarith)
          (by ring) (by linarith [posOpenRoof_corner₀ hx]) (by linarith [posOpenRoof_corner₁ hx])
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  obtain ⟨Fm, Gm, band⟩ := B
  have low := fun c (hc : c ∈ Icc s b) => U.track_at (ε := 1) hs hc Xs Ts
    (by norm_num [posOpenFloor, poly]) (by norm_num [posOpenFloor, poly])
    posOpenLowVac_zero.1 posOpenLowVac_zero.2.1 posOpenLowVac_zero.2.2 posOpenLowVac_bend
    posOpenLowCurv_zero.1 posOpenLowCurv_zero.2.1 posOpenLowCurv_zero.2.2 posOpenLowCurv_bend
    (U.cubes_lower (c := 1*L) (by linarith) posOpenFloor_mono
      (by norm_num [posOpenFloor, poly]) Xd Fm (fun y hy => sub_nonneg.mpr (band y hy).1))
    (gap_lower (c := -(1*k)) (by linarith) Fm)
    (start_up U.launch (by norm_num) (by norm_num))
    (by linarith [mul_nonneg l₀ (neg_nonneg.mpr posOpenLowVac_third.le),
      mul_pos (neg_pos.mpr k₁) posOpenLowCurv_third])
  have high := fun c (hc : c ∈ Icc s b) => U.track_at (ε := -1) hs hc Xs Ts
    (by norm_num [posOpenRoof, poly]) (by norm_num [posOpenRoof, poly])
    posOpenHighVac_zero.1 posOpenHighVac_zero.2.1 posOpenHighVac_zero.2.2 posOpenHighVac_bend
    posOpenHighCurv_zero.1 posOpenHighCurv_zero.2.1 posOpenHighCurv_zero.2.2 posOpenHighCurv_bend
    (U.cubes_upper (c := -1*L) (by linarith) Gm
      (fun y hy => sub_nonneg.mpr (band y hy).2))
    (gap_upper (c := -(-1*k)) (by linarith) Gm)
    (start_down R₀ U.launch (by linarith [mul_nonneg l₀ (by linarith : (0:ℝ) ≤ 1/30 - L)])
      (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ -k) (by linarith : (0:ℝ) ≤ k + 1/3)]))
    (by linarith [mul_nonneg l₀ posOpenHighVac_third.le,
      mul_pos_of_neg_of_neg k₁ posOpenHighCurv_third])
  have l₂ := low t ht
  have l₃ := low b hb₁
  have h₂ := high t ht
  have h₃ := high b hb₁
  rw [Xt] at l₂ h₂
  rw [Xb] at l₃ h₃
  norm_num at l₂ l₃ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left posOpenLowVac_two l₀,
      mul_le_mul_of_nonpos_left posOpenLowCurv_two k₁.le]
  · linarith [mul_le_mul_of_nonneg_left posOpenHighVac_two l₀,
      mul_le_mul_of_nonpos_left posOpenHighCurv_two k₁.le]
  · linarith [mul_le_mul_of_nonneg_left posOpenLowVac_one l₀,
      mul_le_mul_of_nonpos_left posOpenLowCurv_one k₁.le]
  · linarith [mul_le_mul_of_nonneg_left posOpenHighVac_one l₀,
      mul_le_mul_of_nonpos_left posOpenHighCurv_one k₁.le]

/-- The launch rate when `Λ ≤ 0` and `k < 0`. -/
theorem negOpen_rates (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b)
    (Xs : X s = 1/3) (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 0) (k₀ : -1/3 ≤ k) (k₁ : k ≤ 0) :
    5 + (-1499/10000)*L + 483/5000*k ≤ R 0 ∧ R 0 ≤ 5 + (-1271/5000)*L + 159/2000*k := by
  obtain ⟨r₁, r₂⟩ := U.crude hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have band := U.boot hs Xs Ts ht Xt Tt (by linarith) (by linarith) (by linarith)
    (by linarith)
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have up := U.launch_rate hs Xs Ts (ε := 1) (m := 0) bootRoofCube bootFloorLine
    bootRoofCube_zero.1 bootRoofCube_zero.2.1 bootRoofCube_zero.2.2
    bootFloorLine_zero.1 bootFloorLine_zero.2.1 bootFloorLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootRoofCube_bend, bootFloorLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonpos_left cF l₁, mul_le_mul_of_nonpos_left cR l₁,
        mul_le_mul_of_nonpos_left h₁ k₁, mul_le_mul_of_nonpos_left h₂ k₁])
  have dn := U.launch_rate hs Xs Ts (ε := -1) (m := 0) bootFloorCube bootRoofLine
    bootFloorCube_zero.1 bootFloorCube_zero.2.1 bootFloorCube_zero.2.2
    bootRoofLine_zero.1 bootRoofLine_zero.2.1 bootRoofLine_zero.2.2
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := band y hy
      rw [bootFloorCube_bend, bootRoofLine_bend]
      have cF := pow_le_pow_left₀ (by linarith [bootFloor_ge (U.light_nonneg (sub hy))])
        h₁ 3
      have cR := pow_le_pow_left₀ (by linarith [U.one_le (sub hy)]) h₂ 3
      linarith [mul_le_mul_of_nonpos_left cF l₁, mul_le_mul_of_nonpos_left cR l₁,
        mul_le_mul_of_nonpos_left h₁ k₁, mul_le_mul_of_nonpos_left h₂ k₁])
  rw [bootRoofCube_third, bootFloorLine_third] at up
  rw [bootFloorCube_third, bootRoofLine_third] at dn
  constructor
  · exact rate_lower (p := (-126406073/10628820000)) (q := 2147/291600) r₁ (by linarith)
      (mul_nonneg_of_nonpos_of_nonpos l₁ (by linarith))
      (mul_nonneg_of_nonpos_of_nonpos k₁ (by linarith))
  · exact rate_upper (p := (-205897763/10628820000)) (q := 1841/291600) r₁ (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg l₁ (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg k₁ (by linarith))

/-- The brackets when `Λ ≤ 0` and `k < 0`: with the readings of the example, `T(t) - 20/9`
and `T(b) - 5` lie strictly between linear forms in `L` and `k`. -/
theorem negOpen (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc s b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (Xb : X b = 1)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 0) (k₀ : -1/3 ≤ k) (k₁ : k < 0) :
    401/1000*L + (-47/1000)*k < T t - 20/9 ∧ T t - 20/9 < 189/500*L + (-6/125)*k ∧
      626/125*L + (-36/125)*k < T b - 5 ∧ T b - 5 < 4371/1000*L + (-299/1000)*k := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have ht₀ : t ∈ Icc 0 b := ⟨hs.1.trans ht.1, ht.2⟩
  have hb₁ : b ∈ Icc s b := ⟨hs.2, le_rfl⟩
  have R₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  obtain ⟨lo, hi⟩ := U.negOpen_rates hs Xs Ts ht₀ Xt Tt l₀ l₁ k₀ k₁.le
  have Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc (0:ℝ) 1 := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  have hU₁ : -(2623/75000) ≤ (-1271/5000)*L + 159/2000*k := by linarith
  have hU₂ : (-1271/5000)*L + 159/2000*k ≤ 2623/75000 := by linarith
  have hu : ((-1271/5000)*L + 159/2000*k)^2 ≤ 6880129/5625000000 :=
    (sq_le_sq' hU₁ hU₂).trans (by norm_num)
  have B := U.between hb (β := negOpenFloor) (γ := negOpenRoof)
    (by norm_num [negOpenFloor, poly]) (by norm_num [negOpenRoof, poly])
    (by norm_num [negOpenFloor, poly, slope, scaled]; linarith)
    (by norm_num [negOpenRoof, poly, slope, scaled]; linarith)
    (fun y hy hβ hγ => by
      have hx := Xd y hy
      have f₁ := negOpenFloor_one hx
      have g₁ := negOpenRoof_one hx
      have cβ := pow_le_pow_left₀ (by linarith) hβ 3
      have cγ := pow_le_pow_left₀ (by linarith) hγ 3
      constructor
      · exact floor_push (cl := (-1499/10000)) (el := 483/5000) (Lc := (-1/30)) (kc := 0)
          (θ := -30*L) (m := poly negOpenRoof (X y)) (M := poly negOpenFloor (X y)) U.launch
          (by linarith) (mul_nonneg_of_nonpos_of_nonpos l₁ (sub_nonpos.mpr cγ))
          (mul_nonneg_of_nonpos_of_nonpos k₁.le (sub_nonpos.mpr hβ)) (by linarith) (by linarith)
          (by ring) (by linarith [negOpenFloor_corner₀ hx]) (by linarith [negOpenFloor_corner₁ hx])
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact roof_push (cu := (-1271/5000)) (eu := 159/2000) (u := 6880129/5625000000)
          (Lc := (-1/30)) (kc := (-1/3)) (θ := -30*L) (m := poly negOpenFloor (X y))
          (M := poly negOpenRoof (X y)) U.launch R₀.le (by linarith) hu
          (mul_nonpos_of_nonpos_of_nonneg l₁ (sub_nonneg.mpr cβ))
          (mul_nonpos_of_nonpos_of_nonneg k₁.le (sub_nonneg.mpr hγ)) (by linarith) (by linarith)
          (by ring) (by linarith [negOpenRoof_corner₀ hx]) (by linarith [negOpenRoof_corner₁ hx])
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  obtain ⟨Fm, Gm, band⟩ := B
  have low := fun c (hc : c ∈ Icc s b) => U.track_at (ε := 1) hs hc Xs Ts
    (by norm_num [negOpenRoof, poly]) (by norm_num [negOpenFloor, poly])
    negOpenLowVac_zero.1 negOpenLowVac_zero.2.1 negOpenLowVac_zero.2.2 negOpenLowVac_bend
    negOpenLowCurv_zero.1 negOpenLowCurv_zero.2.1 negOpenLowCurv_zero.2.2 negOpenLowCurv_bend
    (U.cubes_upper (c := 1*L) (by linarith) Gm
      (fun y hy => sub_nonneg.mpr (band y hy).2))
    (gap_lower (c := -(1*k)) (by linarith) Fm)
    (start_up U.launch (by norm_num) (by norm_num))
    (by linarith [mul_nonneg (neg_nonneg.mpr l₁) negOpenLowVac_third.le,
      mul_pos (neg_pos.mpr k₁) negOpenLowCurv_third])
  have high := fun c (hc : c ∈ Icc s b) => U.track_at (ε := -1) hs hc Xs Ts
    (by norm_num [negOpenFloor, poly]) (by norm_num [negOpenRoof, poly])
    negOpenHighVac_zero.1 negOpenHighVac_zero.2.1 negOpenHighVac_zero.2.2 negOpenHighVac_bend
    negOpenHighCurv_zero.1 negOpenHighCurv_zero.2.1 negOpenHighCurv_zero.2.2 negOpenHighCurv_bend
    (U.cubes_lower (c := -1*L) (by linarith) negOpenFloor_mono
      (by norm_num [negOpenFloor, poly]) Xd Fm (fun y hy => sub_nonneg.mpr (band y hy).1))
    (gap_upper (c := -(-1*k)) (by linarith) Gm)
    (start_down R₀ U.launch
        (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ -L) (by linarith : (0:ℝ) ≤ L + 1/30)])
      (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ -k) (by linarith : (0:ℝ) ≤ k + 1/3)]))
    (by linarith [mul_nonneg_of_nonpos_of_nonpos l₁ negOpenHighVac_third.le,
      mul_pos_of_neg_of_neg k₁ negOpenHighCurv_third])
  have l₂ := low t ht
  have l₃ := low b hb₁
  have h₂ := high t ht
  have h₃ := high b hb₁
  rw [Xt] at l₂ h₂
  rw [Xb] at l₃ h₃
  norm_num at l₂ l₃ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonpos_left negOpenLowVac_two l₁,
      mul_le_mul_of_nonpos_left negOpenLowCurv_two k₁.le]
  · linarith [mul_le_mul_of_nonpos_left negOpenHighVac_two l₁,
      mul_le_mul_of_nonpos_left negOpenHighCurv_two k₁.le]
  · linarith [mul_le_mul_of_nonpos_left negOpenLowVac_one l₁,
      mul_le_mul_of_nonpos_left negOpenLowCurv_one k₁.le]
  · linarith [mul_le_mul_of_nonpos_left negOpenHighVac_one l₁,
      mul_le_mul_of_nonpos_left negOpenHighCurv_one k₁.le]

end Bent

end
end Theory.EventGeometry.Feedback
