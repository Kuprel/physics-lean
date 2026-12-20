import math.EventFeedbackWindow

/-!
# Curved histories in light units

`EventFeedbackInterval` bounds the vacuum term in flat space with barriers on
the scale and a chain of differences. This file sets up the same method when
space has curvature `k`, for the quadrant modules `EventFeedbackClosed` and
`EventFeedbackOpen`.

`Bent` is a curved expanding history of the example in light units. Against
light time, proper time has slope `a`, the scale `a` has slope `R`, and `R` has
slope `3K/25 + 2La³/3 - ka`, where `L = Λπ²` and `k` now stands for the
curvature times `π²`. The launch constraint is `3R(0)² = K + L - 3k`.

The file proves

* `Bent.between`: a floor and a roof held together, by a first exit from the
  band between them, since with curvature each barrier may need the other;
* `Bent.track_at`: the chain of differences with one gap polynomial for the
  vacuum term and one for the curvature;
* `Bent.crude` and `Bent.boot`: when `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3`, the fit
  at the first event puts the launch rate between `43/10` and `57/10`, and two
  quadratics bound the scale up to the first event;
* `floor_push` and `roof_push`: bounds on a barrier's second derivative at two
  corners of a range of the vacuum term give the push condition inside it;
* `probe_bent_units`: every probe history in a space of curvature `k` gives a
  `Bent` history in light units.

The bounds `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## A band held from both sides -/

/-- First exit from a band. `e₀` and `f₀` change at a positive multiple of `e₁`
and `f₁`, which change at the same multiple of `g` and `h`, and `g` and `h` are
nonnegative wherever `e₀` and `f₀` both are. If `e₀` and `f₀` start nonnegative
and `e₁` and `f₁` positive, all four keep their signs. -/
theorem stays_two {e₀ e₁ g f₀ f₁ h w : ℝ → ℝ} {c : ℝ}
    (d₀ : ∀ y ∈ Icc 0 c, HasDerivAt e₀ (w y*e₁ y) y)
    (d₁ : ∀ y ∈ Icc 0 c, HasDerivAt e₁ (w y*g y) y)
    (d₂ : ∀ y ∈ Icc 0 c, HasDerivAt f₀ (w y*f₁ y) y)
    (d₃ : ∀ y ∈ Icc 0 c, HasDerivAt f₁ (w y*h y) y)
    (w₀ : ∀ y ∈ Icc 0 c, 0 < w y)
    (keep : ∀ y ∈ Icc 0 c, 0 ≤ e₀ y → 0 ≤ f₀ y → 0 ≤ g y ∧ 0 ≤ h y)
    (z₀ : 0 ≤ e₀ 0) (z₁ : 0 < e₁ 0) (z₂ : 0 ≤ f₀ 0) (z₃ : 0 < f₁ 0) :
    ∀ y ∈ Icc 0 c, 0 ≤ e₀ y ∧ 0 ≤ f₀ y ∧ 0 < e₁ y ∧ 0 < f₁ y := by
  have up : ∀ {u v : ℝ → ℝ} {m : ℝ}, Icc 0 m ⊆ Icc 0 c →
      (∀ y ∈ Icc 0 c, HasDerivAt u (w y*v y) y) → (∀ y ∈ Ioo 0 m, 0 ≤ v y) →
      MonotoneOn u (Icc 0 m) := fun sub d p =>
    rises (fun y hy => d y (sub hy)) (fun y hy => mul_nonneg
      (w₀ y (sub (Ioo_subset_Icc_self hy))).le (p y hy))
  have pos : ∀ y ∈ Icc 0 c, 0 < min (e₁ y) (f₁ y) := by
    by_contra! hn
    obtain ⟨y₀, hy₀, n₀⟩ := hn
    have cl : IsClosed (Icc 0 c ∩ (fun y => min (e₁ y) (f₁ y)) ⁻¹' Iic 0) :=
      (ContinuousOn.inf (HasDerivAt.continuousOn d₁)
        (HasDerivAt.continuousOn d₃)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have bdd : BddBelow (Icc 0 c ∩ (fun y => min (e₁ y) (f₁ y)) ⁻¹' Iic 0) :=
      ⟨0, fun y hy => hy.1.1⟩
    have mZ := cl.csInf_mem ⟨y₀, hy₀, n₀⟩ bdd
    set m := sInf (Icc 0 c ∩ (fun y => min (e₁ y) (f₁ y)) ⁻¹' Iic 0)
    have m₀ : 0 ≤ m := mZ.1.1
    have sub : Icc 0 m ⊆ Icc 0 c := Icc_subset_Icc_right mZ.1.2
    have below : ∀ y ∈ Ioo 0 m, 0 < e₁ y ∧ 0 < f₁ y := fun y hy => by
      have q : 0 < min (e₁ y) (f₁ y) := by
        by_contra! q
        exact notMem_of_lt_csInf hy.2 bdd ⟨⟨hy.1.le, hy.2.le.trans mZ.1.2⟩, q⟩
      exact ⟨q.trans_le (min_le_left _ _), q.trans_le (min_le_right _ _)⟩
    have me₀ := up sub d₀ (fun y hy => (below y hy).1.le)
    have mf₀ := up sub d₂ (fun y hy => (below y hy).2.le)
    have kp : ∀ y ∈ Ioo 0 m, 0 ≤ g y ∧ 0 ≤ h y := fun y hy =>
      keep y (sub (Ioo_subset_Icc_self hy))
        (z₀.trans (me₀ ⟨le_rfl, m₀⟩ (Ioo_subset_Icc_self hy) hy.1.le))
        (z₂.trans (mf₀ ⟨le_rfl, m₀⟩ (Ioo_subset_Icc_self hy) hy.1.le))
    have me₁ := up sub d₁ (fun y hy => (kp y hy).1)
    have mf₁ := up sub d₃ (fun y hy => (kp y hy).2)
    have q : min (e₁ m) (f₁ m) ≤ 0 := mZ.2
    have a₁ := me₁ ⟨le_rfl, m₀⟩ ⟨m₀, le_rfl⟩ m₀
    have a₂ := mf₁ ⟨le_rfl, m₀⟩ ⟨m₀, le_rfl⟩ m₀
    have : 0 < min (e₁ m) (f₁ m) := lt_min (z₁.trans_le a₁) (z₃.trans_le a₂)
    linarith
  have hpos : ∀ x ∈ Icc 0 c, 0 < e₁ x ∧ 0 < f₁ x := fun x hx =>
    ⟨(pos x hx).trans_le (min_le_left _ _), (pos x hx).trans_le (min_le_right _ _)⟩
  intro y hy
  have sub : Icc 0 y ⊆ Icc 0 c := Icc_subset_Icc_right hy.2
  have me := up sub d₀ (fun x hx => (hpos x (sub (Ioo_subset_Icc_self hx))).1.le)
  have mf := up sub d₂ (fun x hx => (hpos x (sub (Ioo_subset_Icc_self hx))).2.le)
  exact ⟨z₀.trans (me ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1),
    z₂.trans (mf ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1), (hpos y hy).1, (hpos y hy).2⟩

/-! ## Mesh certificates on an interval -/

/-- The nodes of a mesh certificate increase, so the last is past the first. -/
theorem Mesh.le_last {P N : ℝ → ℝ} : ∀ (l : List ℝ) (u : ℝ), Mesh P N u l → u ≤ Mesh.last u l
  | [], _, _ => le_rfl
  | v :: l, u, h => by
    simp only [Mesh] at h
    simp only [Mesh.last]
    exact h.1.trans (Mesh.le_last l v h.2.2)

/-- If `P` and `N` increase on `[0, E]`, a mesh certificate inside it gives
`N ≤ P` between its first and last nodes. -/
theorem Mesh.holds_on {P N : ℝ → ℝ} {E : ℝ} (hP : MonotoneOn P (Icc 0 E))
    (hN : MonotoneOn N (Icc 0 E)) :
    ∀ (l : List ℝ) (u : ℝ), 0 ≤ u → Mesh.last u l ≤ E → Mesh P N u l →
      ∀ x ∈ Icc u (Mesh.last u l), N x ≤ P x
  | [], u, _, _, h, x, hx => by
    simp only [Mesh.last] at hx
    simp only [Mesh] at h
    rwa [le_antisymm hx.2 hx.1]
  | v :: l, u, u₀, uE, h, x, hx => by
    simp only [Mesh.last] at hx uE
    simp only [Mesh] at h
    obtain ⟨uv, nv, h'⟩ := h
    have vE : v ≤ E := (Mesh.le_last l v h').trans uE
    rcases le_or_gt x v with xv | xv
    · have x₀ : 0 ≤ x := u₀.trans hx.1
      have xE : x ≤ E := xv.trans vE
      calc N x ≤ N v := hN ⟨x₀, xE⟩ ⟨u₀.trans uv, vE⟩ xv
        _ ≤ P u := nv
        _ ≤ P x := hP ⟨u₀, uv.trans vE⟩ ⟨x₀, xE⟩ hx.1
    · exact Mesh.holds_on hP hN l v (u₀.trans uv) uE h' x ⟨xv.le, hx.2⟩

/-! ## Curved histories in light units -/

/-- A curved expanding history of the example in light units, on the label
interval `[0, b]`: light time `X`, proper time `T`, scale `a`, the rate
`R = π a² H`, a positive rate `w` of the label, the coupling `K = κπ²`, the
vacuum term `L = Λπ²` and the curvature term `k`, the curvature times `π²`.
Against light time, `T` has slope `a`, `a` has slope `R` and `R` has slope
`3K/25 + 2La³/3 - ka`. -/
structure Bent (X T a R w : ℝ → ℝ) (K L k b : ℝ) : Prop where
  dX : ∀ y ∈ Icc 0 b, HasDerivAt X (w y) y
  dT : ∀ y ∈ Icc 0 b, HasDerivAt T (w y*a y) y
  da : ∀ y ∈ Icc 0 b, HasDerivAt a (w y*R y) y
  dR : ∀ y ∈ Icc 0 b, HasDerivAt R (w y*(3*K/25 + 2*L/3*a y^3 - k*a y)) y
  rate : ∀ y ∈ Icc 0 b, 0 < w y
  rise : ∀ y ∈ Icc 0 b, 0 < R y
  X0 : X 0 = 0
  T0 : T 0 = 0
  a0 : a 0 = 1
  launch : 3*R 0^2 = K + L - 3*k

namespace Bent
variable {X T a R w : ℝ → ℝ} {K L k b : ℝ}

theorem along (U : Bent X T a R w K L k b) (l : List ℝ) {y : ℝ} (hy : y ∈ Icc 0 b) :
    HasDerivAt (fun y => poly l (X y)) (w y*poly (slope l) (X y)) y :=
  ((poly_slope l (X y)).comp y (U.dX y hy)).congr_deriv (mul_comm _ _)

theorem scale_mono (U : Bent X T a R w K L k b) : MonotoneOn a (Icc 0 b) :=
  rises U.da (fun y hy => (mul_pos (U.rate y (Ioo_subset_Icc_self hy))
    (U.rise y (Ioo_subset_Icc_self hy))).le)

theorem light_mono (U : Bent X T a R w K L k b) : StrictMonoOn X (Icc 0 b) :=
  rises_strict U.dX (fun y hy => U.rate y (Ioo_subset_Icc_self hy))

theorem one_le (U : Bent X T a R w K L k b) {y : ℝ} (hy : y ∈ Icc 0 b) : 1 ≤ a y := by
  have q := U.scale_mono ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  rwa [U.a0] at q

theorem light_nonneg (U : Bent X T a R w K L k b) {y : ℝ} (hy : y ∈ Icc 0 b) : 0 ≤ X y := by
  have q := U.light_mono.monotoneOn ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  rwa [U.X0] at q

/-- Proper time against the cubic `x + R(0)x²/2 + (K/50 + m/6)x³` and two
comparison polynomials: `S` for the cube of the scale and `Z` for the scale. -/
theorem compare (U : Bent X T a R w K L k b) {c ε m : ℝ} (hc : c ∈ Icc 0 b) (S Z : List ℝ)
    (S0 : poly S 0 = 0) (S1 : poly (slope S) 0 = 0) (S2 : poly (slope (slope S)) 0 = 0)
    (Z0 : poly Z 0 = 0) (Z1 : poly (slope Z) 0 = 0) (Z2 : poly (slope (slope Z)) 0 = 0)
    (side : ∀ y ∈ Icc 0 c, 0 ≤ ε*(2*L/3*(a y^3 - poly (slope (slope (slope S))) (X y)) -
      k*(a y - poly (slope (slope (slope Z))) (X y)) - m)) :
    0 ≤ ε*(T c - (X c + R 0/2*X c^2 + (K/50 + m/6)*X c^3) - 2*L/3*poly S (X c) +
      k*poly Z (X c)) := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  set G : List ℝ := [0, 1, R 0/2, K/50 + m/6] with hG
  have G0 : ∀ x, poly G x = x + R 0/2*x^2 + (K/50 + m/6)*x^3 := fun x => by
    simp only [hG, poly]
    ring
  have G1 : poly (slope G) 0 = 1 := by
    simp only [hG, poly, slope, scaled]
    push_cast
    ring
  have G2 : poly (slope (slope G)) 0 = R 0 := by
    simp only [hG, poly, slope, scaled]
    push_cast
    ring
  have G3 : ∀ x, poly (slope (slope (slope G))) x = 3*K/25 + m := fun x => by
    simp only [hG, poly, slope, scaled]
    push_cast
    ring
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(T y - poly G (X y) - 2*L/3*poly S (X y) + k*poly Z (X y)))
      (w y*(ε*(a y - poly (slope G) (X y) - 2*L/3*poly (slope S) (X y) +
        k*poly (slope Z) (X y)))) y := fun y hy =>
    (((((U.dT y (sub hy)).sub (U.along G (sub hy))).sub
      ((U.along S (sub hy)).const_mul (2*L/3))).add
      ((U.along Z (sub hy)).const_mul k)).const_mul ε).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(a y - poly (slope G) (X y) - 2*L/3*poly (slope S) (X y) +
        k*poly (slope Z) (X y)))
      (w y*(ε*(R y - poly (slope (slope G)) (X y) - 2*L/3*poly (slope (slope S)) (X y) +
        k*poly (slope (slope Z)) (X y)))) y := fun y hy =>
    (((((U.da y (sub hy)).sub (U.along (slope G) (sub hy))).sub
      ((U.along (slope S) (sub hy)).const_mul (2*L/3))).add
      ((U.along (slope Z) (sub hy)).const_mul k)).const_mul ε).congr_deriv (by ring)
  have d₂ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(R y - poly (slope (slope G)) (X y) - 2*L/3*poly (slope (slope S)) (X y) +
        k*poly (slope (slope Z)) (X y)))
      (w y*(ε*(3*K/25 + 2*L/3*a y^3 - k*a y - poly (slope (slope (slope G))) (X y) -
        2*L/3*poly (slope (slope (slope S))) (X y) +
        k*poly (slope (slope (slope Z))) (X y)))) y := fun y hy =>
    (((((U.dR y (sub hy)).sub (U.along (slope (slope G)) (sub hy))).sub
      ((U.along (slope (slope S)) (sub hy)).const_mul (2*L/3))).add
      ((U.along (slope (slope Z)) (sub hy)).const_mul k)).const_mul ε).congr_deriv (by ring)
  have q := triple d₀ d₁ d₂ (fun y hy => (U.rate y (sub hy)).le)
    (fun y hy => by
      have := side y hy
      rw [G3]
      linarith)
    (by simp only [U.X0, U.T0, G0, S0, Z0]; norm_num)
    (by simp only [U.X0, U.a0, G1, S1, Z1]; norm_num)
    (by simp only [U.X0, G2, S2, Z2]; norm_num)
    c ⟨hc.1, le_rfl⟩
  simpa only [G0] using q

/-- The fit at the first event, where light time is `1/3` and proper time
`2/3`, against the comparison polynomials of `compare`. -/
theorem launch_rate (U : Bent X T a R w K L k b) {s ε m : ℝ} (hs : s ∈ Icc 0 b)
    (Xs : X s = 1/3) (Ts : T s = 2/3) (S Z : List ℝ)
    (S0 : poly S 0 = 0) (S1 : poly (slope S) 0 = 0) (S2 : poly (slope (slope S)) 0 = 0)
    (Z0 : poly Z 0 = 0) (Z1 : poly (slope Z) 0 = 0) (Z2 : poly (slope (slope Z)) 0 = 0)
    (side : ∀ y ∈ Icc 0 s, 0 ≤ ε*(2*L/3*(a y^3 - poly (slope (slope (slope S))) (X y)) -
      k*(a y - poly (slope (slope (slope Z))) (X y)) - m)) :
    0 ≤ ε*(450*(L*(1/1350 - 2/3*poly S (1/3)) + k*(poly Z (1/3) - 1/450) - m/162) -
      (R 0 - 5)*(R 0 + 30)) := by
  have h := U.compare hs S Z S0 S1 S2 Z0 Z1 Z2 side
  rw [Xs, Ts] at h
  have Kl : K = 3*R 0^2 - L + 3*k := by linarith [U.launch]
  rw [Kl] at h
  linarith

/-- Two barriers at once. A floor `β` and a roof `γ` start at the scale with
slopes below and above its rate. If, wherever the scale lies between them,
`β''` stays below the slope of `R` and `γ''` above it, the scale stays between
them and both gaps grow. -/
theorem between (U : Bent X T a R w K L k b) {c : ℝ} (hc : c ∈ Icc 0 b) {β γ : List ℝ}
    (β0 : poly β 0 = 1) (γ0 : poly γ 0 = 1)
    (β1 : poly (slope β) 0 < R 0) (γ1 : R 0 < poly (slope γ) 0)
    (push : ∀ y ∈ Icc 0 c, poly β (X y) ≤ a y → a y ≤ poly γ (X y) →
      poly (slope (slope β)) (X y) ≤ 3*K/25 + 2*L/3*a y^3 - k*a y ∧
      3*K/25 + 2*L/3*a y^3 - k*a y ≤ poly (slope (slope γ)) (X y)) :
    MonotoneOn (fun y => a y - poly β (X y)) (Icc 0 c) ∧
      MonotoneOn (fun y => poly γ (X y) - a y) (Icc 0 c) ∧
      ∀ y ∈ Icc 0 c, poly β (X y) ≤ a y ∧ a y ≤ poly γ (X y) := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => a y - poly β (X y))
      (w y*(R y - poly (slope β) (X y))) y := fun y hy =>
    ((U.da y (sub hy)).sub (U.along β (sub hy))).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => R y - poly (slope β) (X y))
      (w y*(3*K/25 + 2*L/3*a y^3 - k*a y - poly (slope (slope β)) (X y))) y := fun y hy =>
    ((U.dR y (sub hy)).sub (U.along (slope β) (sub hy))).congr_deriv (by ring)
  have d₂ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => poly γ (X y) - a y)
      (w y*(poly (slope γ) (X y) - R y)) y := fun y hy =>
    ((U.along γ (sub hy)).sub (U.da y (sub hy))).congr_deriv (by ring)
  have d₃ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => poly (slope γ) (X y) - R y)
      (w y*(poly (slope (slope γ)) (X y) - (3*K/25 + 2*L/3*a y^3 - k*a y))) y := fun y hy =>
    ((U.along (slope γ) (sub hy)).sub (U.dR y (sub hy))).congr_deriv (by ring)
  have q := stays_two d₀ d₁ d₂ d₃ (fun y hy => U.rate y (sub hy))
    (fun y hy e f => by
      obtain ⟨p₁, p₂⟩ := push y hy (sub_nonneg.mp e) (sub_nonneg.mp f)
      exact ⟨sub_nonneg.mpr p₁, sub_nonneg.mpr p₂⟩)
    (by simp [U.X0, U.a0, β0]) (by simp only [U.X0]; linarith)
    (by simp [U.X0, U.a0, γ0]) (by simp only [U.X0]; linarith)
  refine ⟨rises d₀ (fun y hy => mul_nonneg (U.rate y (sub (Ioo_subset_Icc_self hy))).le
      (q y (Ioo_subset_Icc_self hy)).2.2.1.le),
    rises d₂ (fun y hy => mul_nonneg (U.rate y (sub (Ioo_subset_Icc_self hy))).le
      (q y (Ioo_subset_Icc_self hy)).2.2.2.le),
    fun y hy => ⟨sub_nonneg.mp (q y hy).1, sub_nonneg.mp (q y hy).2.1⟩⟩

/-- Above an increasing floor, the gap between the cubes grows. -/
theorem cubes_lower (U : Bent X T a R w K L k b) {β : List ℝ} {c e : ℝ} (c₀ : 0 ≤ c)
    (βm : MonotoneOn (poly β) (Icc 0 e)) (β0 : poly β 0 = 1)
    (Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 e)
    (gm : MonotoneOn (fun y => a y - poly β (X y)) (Icc 0 b))
    (g₀ : ∀ y ∈ Icc 0 b, 0 ≤ a y - poly β (X y)) :
    MonotoneOn (fun y => c*(a y^3 - poly β (X y)^3)) (Icc 0 b) := by
  intro y₁ h₁ y₂ h₂ le
  have q₀ : 0 ≤ poly β (X y₁) := by
    have m := βm ⟨le_rfl, (Xd y₁ h₁).1.trans (Xd y₁ h₁).2⟩ (Xd y₁ h₁) (Xd y₁ h₁).1
    rw [β0] at m
    linarith
  exact mul_le_mul_of_nonneg_left (cubes_spread q₀ (βm (Xd y₁ h₁) (Xd y₂ h₂)
    (U.light_mono.monotoneOn h₁ h₂ le)) (g₀ y₁ h₁) (gm h₁ h₂ le)) c₀

/-- Below a roof, the gap between the cubes shrinks. -/
theorem cubes_upper (U : Bent X T a R w K L k b) {β : List ℝ} {c : ℝ} (c₀ : c ≤ 0)
    (gm : MonotoneOn (fun y => poly β (X y) - a y) (Icc 0 b))
    (g₀ : ∀ y ∈ Icc 0 b, 0 ≤ poly β (X y) - a y) :
    MonotoneOn (fun y => c*(a y^3 - poly β (X y)^3)) (Icc 0 b) := by
  intro y₁ h₁ y₂ h₂ le
  have q := cubes_spread (by linarith [U.one_le h₁]) (U.scale_mono h₁ h₂ le) (g₀ y₁ h₁)
    (gm h₁ h₂ le)
  have d := mul_le_mul_of_nonpos_left q c₀
  show c*(a y₁^3 - poly β (X y₁)^3) ≤ c*(a y₂^3 - poly β (X y₂)^3)
  linarith

/-- The chain of differences with a gap polynomial `ψ` for the vacuum term and
`χ` for the curvature, where `ψ''' = (2/3)β³ + c₃` and `χ''' = -γ + d₃`. If
`εL(a³ - β(X)³)` and `-εk(a - γ(X))` do not decrease, the start condition holds
and the fit at the first event has the sign `ε`, then every later event up to
`b` has it too, against the calibrated cubic `X + 5X²/2 + 3X³/2`. -/
theorem track_at (U : Bent X T a R w K L k b) {s c ε c₂ c₃ e₂ d₃ : ℝ} {β γ ψ χ : List ℝ}
    (hs : s ∈ Icc 0 b) (hc : c ∈ Icc s b) (Xs : X s = 1/3) (Ts : T s = 2/3)
    (β0 : poly β 0 = 1) (γ0 : poly γ 0 = 1)
    (ψ0 : poly ψ 0 = 0) (ψ1 : poly (slope ψ) 0 = 0) (ψ2 : poly (slope (slope ψ)) 0 = c₂)
    (ψ3 : ∀ x, poly (slope (slope (slope ψ))) x = 2/3*poly β x^3 + c₃)
    (χ0 : poly χ 0 = 0) (χ1 : poly (slope χ) 0 = 0) (χ2 : poly (slope (slope χ)) 0 = e₂)
    (χ3 : ∀ x, poly (slope (slope (slope χ))) x = -poly γ x + d₃)
    (monoL : MonotoneOn (fun y => ε*L*(a y^3 - poly β (X y)^3)) (Icc 0 b))
    (monok : MonotoneOn (fun y => -(ε*k)*(a y - poly γ (X y))) (Icc 0 b))
    (start : 0 < ε*(R 0 - 5 - L*c₂ - k*e₂) → 0 < ε*(3*K/25 - 9 - L*c₃ - k*d₃))
    (fit : 0 < ε*(-(L*poly ψ (1/3) + k*poly χ (1/3)))) :
    0 < ε*(T c - (X c + 5/2*X c^2 + 3/2*X c^3) - L*poly ψ (X c) - k*poly χ (X c)) := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  have s₀ : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    rw [U.X0] at Xs
    norm_num at Xs)
  set G : List ℝ := [0, 1, 5/2, 3/2] with hG
  have G0 : poly G 0 = 0 := by simp [hG, poly]
  have G1 : poly (slope G) 0 = 1 := by
    simp only [hG, poly, slope, scaled]
    norm_num
  have G2 : poly (slope (slope G)) 0 = 5 := by
    simp only [hG, poly, slope, scaled]
    norm_num
  have G3 : ∀ x, poly (slope (slope (slope G))) x = 9 := fun x => by
    simp only [hG, poly, slope, scaled]
    norm_num
  have Gs : poly G (1/3) = 2/3 := by
    simp only [hG, poly]
    norm_num
  have Gx : ∀ x, poly G x = x + 5/2*x^2 + 3/2*x^3 := fun x => by
    simp only [hG, poly]
    ring
  have e₃ : ∀ y, ε*(3*K/25 + 2*L/3*a y^3 - k*a y - poly (slope (slope (slope G))) (X y) -
      L*poly (slope (slope (slope ψ))) (X y) - k*poly (slope (slope (slope χ))) (X y)) =
      ε*(3*K/25 - 9 - L*c₃ - k*d₃) + 2/3*(ε*L*(a y^3 - poly β (X y)^3)) +
        -(ε*k)*(a y - poly γ (X y)) := fun y => by
    rw [G3, ψ3, χ3]
    ring
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(T y - poly G (X y) - L*poly ψ (X y) - k*poly χ (X y)))
      (w y*(ε*(a y - poly (slope G) (X y) - L*poly (slope ψ) (X y) -
        k*poly (slope χ) (X y)))) y := fun y hy =>
    (((((U.dT y (sub hy)).sub (U.along G (sub hy))).sub
      ((U.along ψ (sub hy)).const_mul L)).sub ((U.along χ (sub hy)).const_mul k)).const_mul
      ε).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(a y - poly (slope G) (X y) - L*poly (slope ψ) (X y) -
        k*poly (slope χ) (X y)))
      (w y*(ε*(R y - poly (slope (slope G)) (X y) - L*poly (slope (slope ψ)) (X y) -
        k*poly (slope (slope χ)) (X y)))) y := fun y hy =>
    (((((U.da y (sub hy)).sub (U.along (slope G) (sub hy))).sub
      ((U.along (slope ψ) (sub hy)).const_mul L)).sub
      ((U.along (slope χ) (sub hy)).const_mul k)).const_mul ε).congr_deriv (by ring)
  have d₂ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(R y - poly (slope (slope G)) (X y) - L*poly (slope (slope ψ)) (X y) -
        k*poly (slope (slope χ)) (X y)))
      (w y*(ε*(3*K/25 + 2*L/3*a y^3 - k*a y - poly (slope (slope (slope G))) (X y) -
        L*poly (slope (slope (slope ψ))) (X y) -
        k*poly (slope (slope (slope χ))) (X y)))) y := fun y hy =>
    (((((U.dR y (sub hy)).sub (U.along (slope (slope G)) (sub hy))).sub
      ((U.along (slope (slope ψ)) (sub hy)).const_mul L)).sub
      ((U.along (slope (slope χ)) (sub hy)).const_mul k)).const_mul ε).congr_deriv (by ring)
  have q := passes s₀ hc.1 d₀ d₁ d₂ (fun y hy => U.rate y (sub hy))
    (fun y₁ h₁ y₂ h₂ le => by
      have m₁ : ε*L*(a y₁^3 - poly β (X y₁)^3) ≤ ε*L*(a y₂^3 - poly β (X y₂)^3) :=
        monoL (sub h₁) (sub h₂) le
      have m₂ : -(ε*k)*(a y₁ - poly γ (X y₁)) ≤ -(ε*k)*(a y₂ - poly γ (X y₂)) :=
        monok (sub h₁) (sub h₂) le
      simp only [e₃]
      linarith)
    (by simp [U.X0, U.T0, G0, ψ0, χ0])
    (by simp [U.X0, U.a0, G1, ψ1, χ1])
    (fun p => by
      simp only [U.X0, G2, ψ2, χ2] at p
      simp only [G3, ψ3, χ3, U.X0, U.a0, β0, γ0]
      have := start p
      linarith)
    (by
      simp only [Xs, Ts, Gs]
      linarith)
  rw [Gx] at q
  exact q

/-- When `|L| ≤ 1/30` and `|k| ≤ 1/3`, the readings at the first event and a
proper time of at most `8/3` at the second put the launch rate between `43/10`
and `57/10`. -/
theorem crude (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 1/30) (k₀ : -1/3 ≤ k) (k₁ : k ≤ 1/3) :
    43/10 < R 0 ∧ R 0 < 57/10 := by
  have s₀ : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    rw [U.X0] at Xs
    norm_num at Xs)
  have st : s < t := by
    by_contra! h
    have q := U.light_mono.monotoneOn ht hs h
    rw [Xs, Xt] at q
    norm_num at q
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hs.1.trans hs.2⟩
  -- The second half cycle bounds the scale at the first event by `6`.
  have as6 : a s ≤ 6 := by
    have d : ∀ y ∈ Icc s t, HasDerivAt (fun y => T y - a s*X y) (w y*(a y - a s)) y :=
      fun y hy => ((U.dT y ⟨s₀.le.trans hy.1, hy.2.trans ht.2⟩).sub
        ((U.dX y ⟨s₀.le.trans hy.1, hy.2.trans ht.2⟩).const_mul (a s))).congr_deriv (by ring)
    have m := rises d (fun y hy => mul_nonneg
      (U.rate y ⟨s₀.le.trans hy.1.le, hy.2.le.trans ht.2⟩).le
      (sub_nonneg.mpr (U.scale_mono hs ⟨s₀.le.trans hy.1.le, hy.2.le.trans ht.2⟩ hy.1.le)))
    have q := m ⟨le_rfl, st.le⟩ ⟨st.le, le_rfl⟩ st.le
    simp only [Xs, Ts, Xt] at q
    linarith
  have band : ∀ y ∈ Icc 0 s, 1 ≤ a y ∧ a y ≤ 6 := fun y hy =>
    ⟨U.one_le (sub hy), (U.scale_mono (sub hy) hs hy.2).trans as6⟩
  have cube : ∀ y ∈ Icc 0 s, a y^3 ≤ 216 := fun y hy => by
    have q := pow_le_pow_left₀ (by linarith [(band y hy).1] : (0:ℝ) ≤ a y) (band y hy).2 3
    norm_num at q
    exact q
  have up := U.launch_rate hs Xs Ts (ε := 1) (m := -34/5) [] [] (by simp [poly])
    (by simp [poly, slope]) (by simp [poly, slope]) (by simp [poly]) (by simp [poly, slope])
    (by simp [poly, slope]) (fun y hy => by
      obtain ⟨a₁, a₆⟩ := band y hy
      simp only [slope, poly]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ L + 1/30)
          (pow_nonneg (by linarith : (0:ℝ) ≤ a y) 3),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1/3 - k) (by linarith : (0:ℝ) ≤ a y), cube y hy])
  have dn := U.launch_rate hs Xs Ts (ε := -1) (m := 34/5) [] [] (by simp [poly])
    (by simp [poly, slope]) (by simp [poly, slope]) (by simp [poly]) (by simp [poly, slope])
    (by simp [poly, slope]) (fun y hy => by
      obtain ⟨a₁, a₆⟩ := band y hy
      simp only [slope, poly]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1/30 - L)
          (pow_nonneg (by linarith : (0:ℝ) ≤ a y) 3),
        mul_nonneg (by linarith : (0:ℝ) ≤ k + 1/3) (by linarith : (0:ℝ) ≤ a y), cube y hy])
  simp only [poly] at up dn
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0:ℝ) ≤ R 0 + 43/10)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0:ℝ) ≤ R 0 + 57/10)]

end Bent

/-! ## The first stretch -/

/-- A floor up to the first event. -/
def bootFloor : List ℝ := [1, 43/10, 11/5]

/-- A roof up to the first event. -/
def bootRoof : List ℝ := [1, 57/10, 7]

/-- Three antiderivatives of the cube of the first floor. -/
def bootFloorCube : List ℝ :=
  [0, 0, 0, 1/6, 43/80, 2069/2000, 136267/120000, 22759/35000, 5203/28000, 1331/63000]

/-- Three antiderivatives of the cube of the first roof. -/
def bootRoofCube : List ℝ :=
  [0, 0, 0, 1/6, 57/80, 3949/2000, 141531/40000, 3949/1000, 399/160, 49/72]

/-- Three antiderivatives of the first floor. -/
def bootFloorLine : List ℝ := [0, 0, 0, 1/6, 43/240, 11/300]

/-- Three antiderivatives of the first roof. -/
def bootRoofLine : List ℝ := [0, 0, 0, 1/6, 19/80, 7/60]

theorem bootFloor_ge {x : ℝ} (x₀ : 0 ≤ x) : 1 ≤ poly bootFloor x := by
  simp only [bootFloor, poly]
  nlinarith [mul_nonneg x₀ x₀]

theorem bootRoof_le {x : ℝ} (x₀ : 0 ≤ x) (x₁ : x ≤ 1/3) : poly bootRoof x ≤ 331/90 := by
  simp only [bootRoof, poly]
  nlinarith [mul_nonneg x₀ (by linarith : (0:ℝ) ≤ 1/3 - x)]

theorem bootFloorCube_zero : poly bootFloorCube 0 = 0 ∧ poly (slope bootFloorCube) 0 = 0 ∧
    poly (slope (slope bootFloorCube)) 0 = 0 := by
  norm_num [bootFloorCube, poly, slope, scaled]

theorem bootRoofCube_zero : poly bootRoofCube 0 = 0 ∧ poly (slope bootRoofCube) 0 = 0 ∧
    poly (slope (slope bootRoofCube)) 0 = 0 := by
  norm_num [bootRoofCube, poly, slope, scaled]

theorem bootFloorLine_zero : poly bootFloorLine 0 = 0 ∧ poly (slope bootFloorLine) 0 = 0 ∧
    poly (slope (slope bootFloorLine)) 0 = 0 := by
  norm_num [bootFloorLine, poly, slope, scaled]

theorem bootRoofLine_zero : poly bootRoofLine 0 = 0 ∧ poly (slope bootRoofLine) 0 = 0 ∧
    poly (slope (slope bootRoofLine)) 0 = 0 := by
  norm_num [bootRoofLine, poly, slope, scaled]

theorem bootFloorCube_bend (x : ℝ) :
    poly (slope (slope (slope bootFloorCube))) x = poly bootFloor x^3 := by
  simp only [bootFloorCube, bootFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem bootRoofCube_bend (x : ℝ) :
    poly (slope (slope (slope bootRoofCube))) x = poly bootRoof x^3 := by
  simp only [bootRoofCube, bootRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem bootFloorLine_bend (x : ℝ) :
    poly (slope (slope (slope bootFloorLine))) x = poly bootFloor x := by
  simp only [bootFloorLine, bootFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem bootRoofLine_bend (x : ℝ) :
    poly (slope (slope (slope bootRoofLine))) x = poly bootRoof x := by
  simp only [bootRoofLine, bootRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem bootFloorCube_third : poly bootFloorCube (1/3) = 134279273/7085880000 := by
  norm_num [bootFloorCube, poly]

theorem bootRoofCube_third : poly bootRoofCube (1/3) = 213770963/7085880000 := by
  norm_num [bootRoofCube, poly]

theorem bootFloorLine_third : poly bootFloorLine (1/3) = 2489/291600 := by
  norm_num [bootFloorLine, poly]

theorem bootRoofLine_third : poly bootRoofLine (1/3) = 559/58320 := by
  norm_num [bootRoofLine, poly]

namespace Bent
variable {X T a R w : ℝ → ℝ} {K L k b : ℝ}

/-- Up to the first event the scale lies between the first floor and roof. -/
theorem boot (U : Bent X T a R w K L k b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3)
    (l₀ : -1/30 ≤ L) (l₁ : L ≤ 1/30) (k₀ : -1/3 ≤ k) (k₁ : k ≤ 1/3) :
    ∀ y ∈ Icc 0 s, poly bootFloor (X y) ≤ a y ∧ a y ≤ poly bootRoof (X y) := by
  obtain ⟨r₁, r₂⟩ := U.crude hs Xs Ts ht Xt Tt l₀ l₁ k₀ k₁
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have Kl : K = 3*R 0^2 - L + 3*k := by linarith [U.launch]
  have Xs' : ∀ y ∈ Icc 0 s, 0 ≤ X y ∧ X y ≤ 1/3 := fun y hy =>
    ⟨U.light_nonneg (sub hy), Xs ▸ U.light_mono.monotoneOn (sub hy) hs hy.2⟩
  have B := U.between (c := s) ⟨hs.1, hs.2⟩ (β := bootFloor) (γ := bootRoof)
    (by norm_num [bootFloor, poly]) (by norm_num [bootRoof, poly])
    (by norm_num [bootFloor, poly, slope, scaled]; linarith)
    (by norm_num [bootRoof, poly, slope, scaled]; linarith)
    (fun y hy _ hγ => by
      obtain ⟨x₀, x₁⟩ := Xs' y hy
      have a₁ := U.one_le (sub hy)
      have a₂ : a y ≤ 331/90 := hγ.trans (bootRoof_le x₀ x₁)
      have a3 : a y^3 ≤ (331/90)^3 := pow_le_pow_left₀ (by linarith) a₂ 3
      have c₀ : 0 ≤ 2/3*a y^3 - 3/25 := by nlinarith [one_le_pow₀ (n := 3) a₁]
      rw [Kl]
      constructor
      · norm_num [bootFloor, poly, slope, scaled]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ L + 1/30) c₀,
          mul_nonneg (by linarith : (0:ℝ) ≤ 1/3 - k) (by linarith : (0:ℝ) ≤ a y - 9/25),
          mul_le_mul r₁.le r₁.le (by norm_num) (by linarith : (0:ℝ) ≤ R 0)]
      · norm_num [bootRoof, poly, slope, scaled]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1/30 - L) c₀,
          mul_nonneg (by linarith : (0:ℝ) ≤ k + 1/3) (by linarith : (0:ℝ) ≤ a y - 9/25),
          mul_le_mul r₂.le r₂.le (by linarith) (by norm_num)])
  exact B.2.2

end Bent

/-! ## Algebra for the quadrants -/

/-- An upper bound on `(R₀ - 5)(R₀ + 30)` gives a linear upper bound on the
launch rate `R₀`. -/
theorem rate_upper {R₀ L k p q cu eu : ℝ} (r₁ : 43/10 < R₀)
    (h : (R₀ - 5)*(R₀ + 30) ≤ 450*(L*p + k*q))
    (hL : L*(450*p - cu*(R₀ + 30)) ≤ 0) (hk : k*(450*q - eu*(R₀ + 30)) ≤ 0) :
    R₀ ≤ 5 + cu*L + eu*k := by
  by_contra! hc
  have := mul_pos (sub_pos.mpr hc) (by linarith : (0:ℝ) < R₀ + 30)
  nlinarith

/-- A lower bound on `(R₀ - 5)(R₀ + 30)` gives a linear lower bound on the
launch rate `R₀`. -/
theorem rate_lower {R₀ L k p q cl el : ℝ} (r₁ : 43/10 < R₀)
    (h : 450*(L*p + k*q) ≤ (R₀ - 5)*(R₀ + 30))
    (hL : 0 ≤ L*(450*p - cl*(R₀ + 30))) (hk : 0 ≤ k*(450*q - el*(R₀ + 30))) :
    5 + cl*L + el*k ≤ R₀ := by
  by_contra! hc
  have := mul_pos (sub_pos.mpr hc) (by linarith : (0:ℝ) < R₀ + 30)
  nlinarith

/-- The push condition of a floor. Bounds on `v = β''` at no vacuum term and at
the vacuum term `Lc`, both at the curvature `kc`, give it at `L = θLc` and `k`.
With a lower bound on the launch rate, the slope of `R` then stays above `v`
when `L(a³ - m³)` and `k(M - a)` are nonnegative. -/
theorem floor_push {v R₀ K L k a m M cl el Lc kc θ : ℝ} (launch : 3*R₀^2 = K + L - 3*k)
    (lo : 5 + cl*L + el*k ≤ R₀) (hm : 0 ≤ L*(a^3 - m^3)) (hM : 0 ≤ k*(M - a))
    (θ₀ : 0 ≤ θ) (θ₁ : θ ≤ 1) (hL : L = θ*Lc)
    (h₀ : v ≤ 9 + 18/5*(el*kc) + kc*(9/25 - M))
    (h₁ : v ≤ 9 + 18/5*(cl*Lc + el*kc) + Lc*(2/3*m^3 - 3/25) + kc*(9/25 - M))
    (hk : 0 ≤ (k - kc)*(18/5*el + 9/25 - M)) :
    v ≤ 3*K/25 + 2*L/3*a^3 - k*a := by
  subst hL
  nlinarith [mul_nonneg θ₀ (sub_nonneg.mpr h₁), mul_nonneg (sub_nonneg.mpr θ₁) (sub_nonneg.mpr h₀),
    sq_nonneg (R₀ - 5)]

/-- The push condition of a roof, as `floor_push`, with an upper bound on the
launch rate and `(cu L + eu k)² ≤ u`. -/
theorem roof_push {v R₀ K L k a m M cu eu u Lc kc θ : ℝ} (launch : 3*R₀^2 = K + L - 3*k)
    (R₀₀ : 0 ≤ R₀) (hi : R₀ ≤ 5 + cu*L + eu*k) (hu : (cu*L + eu*k)^2 ≤ u)
    (hm : L*(a^3 - m^3) ≤ 0) (hM : k*(M - a) ≤ 0)
    (θ₀ : 0 ≤ θ) (θ₁ : θ ≤ 1) (hL : L = θ*Lc)
    (h₀ : 9 + 18/5*(eu*kc) + 9/25*u + kc*(9/25 - M) ≤ v)
    (h₁ : 9 + 18/5*(cu*Lc + eu*kc) + 9/25*u + Lc*(2/3*m^3 - 3/25) + kc*(9/25 - M) ≤ v)
    (hk : (k - kc)*(18/5*eu + 9/25 - M) ≤ 0) :
    3*K/25 + 2*L/3*a^3 - k*a ≤ v := by
  subst hL
  nlinarith [mul_nonneg θ₀ (sub_nonneg.mpr h₁), mul_nonneg (sub_nonneg.mpr θ₁) (sub_nonneg.mpr h₀),
    mul_le_mul hi hi R₀₀ (R₀₀.trans hi)]

/-- The start condition of the chain for a lower bracket. -/
theorem start_up {R₀ K L k c₂ c₃ e₂ d₃ : ℝ} (launch : 3*R₀^2 = K + L - 3*k)
    (hc : 0 ≤ L*(18/5*c₂ - 3/25 - c₃)) (hd : 0 ≤ k*(18/5*e₂ + 9/25 - d₃)) :
    0 < 1*(R₀ - 5 - L*c₂ - k*e₂) → 0 < 1*(3*K/25 - 9 - L*c₃ - k*d₃) := by
  intro p
  nlinarith [sq_nonneg (R₀ - 5)]

/-- The start condition of the chain for an upper bracket. -/
theorem start_down {R₀ K L k c₂ c₃ e₂ d₃ : ℝ} (R₀₀ : 0 < R₀) (launch : 3*R₀^2 = K + L - 3*k)
    (hc : L*(18/5*c₂ - 3/25 - c₃) ≤ -(18/25*c₂^2*L^2))
    (hd : k*(18/5*e₂ + 9/25 - d₃) ≤ -(18/25*e₂^2*k^2)) :
    0 < -1*(R₀ - 5 - L*c₂ - k*e₂) → 0 < -1*(3*K/25 - 9 - L*c₃ - k*d₃) := by
  intro p
  have u : R₀ < 5 + (L*c₂ + k*e₂) := by linarith
  have q : R₀^2 < (5 + (L*c₂ + k*e₂))^2 := pow_lt_pow_left₀ u R₀₀.le (by norm_num)
  nlinarith [sq_nonneg (L*c₂ - k*e₂)]

/-- Above a floor, a nonnegative multiple of the gap grows. -/
theorem gap_lower {X a : ℝ → ℝ} {β : List ℝ} {c b : ℝ} (c₀ : 0 ≤ c)
    (gm : MonotoneOn (fun y => a y - poly β (X y)) (Icc 0 b)) :
    MonotoneOn (fun y => c*(a y - poly β (X y))) (Icc 0 b) := fun _ h₁ _ h₂ le =>
  mul_le_mul_of_nonneg_left (gm h₁ h₂ le) c₀

/-- Below a roof, a nonpositive multiple of the gap grows. -/
theorem gap_upper {X a : ℝ → ℝ} {γ : List ℝ} {c b : ℝ} (c₀ : c ≤ 0)
    (gm : MonotoneOn (fun y => poly γ (X y) - a y) (Icc 0 b)) :
    MonotoneOn (fun y => c*(a y - poly γ (X y))) (Icc 0 b) := by
  intro y₁ h₁ y₂ h₂ le
  have m : poly γ (X y₁) - a y₁ ≤ poly γ (X y₂) - a y₂ := gm h₁ h₂ le
  show c*(a y₁ - poly γ (X y₁)) ≤ c*(a y₂ - poly γ (X y₂))
  nlinarith

/-! ## The example -/

/-- A probe history in a space of curvature `k`, in light units, on the label
interval `[0, t]`. -/
theorem probe_bent_units {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g) (u : t ∈ C.D) :
    Bent (fun y => C.η y/π) (fun y => C.τ y/π) C.a (fun y => π*(C.a y^2*C.H y))
      (fun y => C.N y/(C.a y*π)) (κ*π^2) (Λ*π^2) (k*π^2) t := by
  have π₀ := pi_pos
  have π₁ : π ≠ 0 := π₀.ne'
  have sub : Icc 0 t ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch u
  have A := probe_source.1
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, ?_, ?_, C.size0, ?_⟩
  · exact ((C.light y (sub hy)).div_const π).congr_deriv (by rw [div_div])
  · have a₀ := (C.space y (sub hy)).ne'
    exact ((C.proper y (sub hy)).div_const π).congr_deriv (by field_simp)
  · have a₀ := (C.space y (sub hy)).ne'
    exact (C.da y (sub hy)).congr_deriv (by field_simp)
  · have a₀ := (C.space y (sub hy)).ne'
    have I := r.rate_law e (sub hy)
    rw [A] at I
    refine ((C.slopes (sub hy)).2.2.const_mul π).congr_deriv ?_
    rw [I]
    field_simp
    ring
  · exact div_pos (C.lapse y (sub hy)) (mul_pos (C.space y (sub hy)) π₀)
  · show 0 < π*(C.a y^2*C.H y)
    have := C.space y (sub hy)
    have := C.expanding y (sub hy)
    positivity
  · show C.η 0/π = 0
    rw [C.light0, zero_div]
  · show C.τ 0/π = 0
    rw [C.proper0, zero_div]
  · show 3*(π*(C.a 0^2*C.H 0))^2 = κ*π^2 + Λ*π^2 - 3*(k*π^2)
    have l := r.launch_law e
    rw [A, probe_source.2] at l
    rw [C.size0]
    linear_combination π^2*l

end
end Theory.EventGeometry.Feedback
