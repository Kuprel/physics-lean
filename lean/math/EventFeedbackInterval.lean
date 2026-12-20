import math.EventFeedbackVacuum

/-!
# The held-out return bounds the vacuum term

`EventFeedbackVacuum` reads the sign of the vacuum term `Λ` from the fourth
return of the example. This file turns the same reading into an interval.

Write `D = τ_t/π - 20/9` for the gap between proper time at the second
event, in units of `π`, and its calibrated forecast `20/9`. Suppose
`|Λ|π² ≤ 1/10`. Then `D` has the sign of `Λ`, and

* `19Λπ²/50 < D < 41Λπ²/100` when `Λ > 0`;
* `2Λπ²/5 < D < 9Λπ²/25` when `Λ < 0`.

So the ratio `Λπ²/D` lies strictly between `100/41` and `25/9`. A measured
return, read on its half cycle, gives `D` and hence an interval for `Λ`.

The proof works in light units: `X = η/π`, `T = τ/π`, the rate `R = π a²H`,
the coupling `K = κπ²` and `L = Λπ²`. Against light time, proper time has
slope `a`, the scale has slope `R`, and `R` has slope `3K/25 + 2La³/3`.

* The fit at the first event pins `R(0)` near `5`: between `5 - 0.211L` and
  `5` when `L > 0`, between `5` and `5.027` when `L < 0`.
* Polynomial barriers in light time keep the scale between two curves. An
  upper barrier needs a first-exit argument, because the vacuum term feeds
  back through `a³`.
* The chain of differences from `EventFeedbackVacuum` carries the bound from
  the first event to the second.

Each barrier step reduces to finitely many rational inequalities, checked by
`norm_num`. Two of them are certified on a mesh of 39 nodes.

The range `|Λ|π² ≤ 1/10` is an assumption of the proof. No existence theory
for the sourced equations is used: the bounds hold for every history that
reaches the readings.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## Signs along rates -/

/-- A nonnegative derivative inside `[u, c]` makes a function increase on it. -/
theorem rises {f f' : ℝ → ℝ} {u c : ℝ} (d : ∀ y ∈ Icc u c, HasDerivAt f (f' y) y)
    (p : ∀ y ∈ Ioo u c, 0 ≤ f' y) : MonotoneOn f (Icc u c) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc u c) (HasDerivAt.continuousOn d) ?_ ?_ <;>
    rw [interior_Icc]
  · exact fun y hy => (d y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(d y (Ioo_subset_Icc_self hy)).deriv]
    exact p y hy

/-- A positive derivative inside `[u, c]` makes a function strictly increase on it. -/
theorem rises_strict {f f' : ℝ → ℝ} {u c : ℝ} (d : ∀ y ∈ Icc u c, HasDerivAt f (f' y) y)
    (p : ∀ y ∈ Ioo u c, 0 < f' y) : StrictMonoOn f (Icc u c) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u c) (HasDerivAt.continuousOn d) ?_
  rw [interior_Icc]
  intro y hy
  rw [(d y (Ioo_subset_Icc_self hy)).deriv]
  exact p y hy

/-- Three quantities, each changing at a nonnegative multiple of the next, and
the last at the same multiple of a nonnegative quantity, stay nonnegative if
they start so. -/
theorem triple {e₀ e₁ e₂ g w : ℝ → ℝ} {c : ℝ}
    (d₀ : ∀ y ∈ Icc 0 c, HasDerivAt e₀ (w y*e₁ y) y)
    (d₁ : ∀ y ∈ Icc 0 c, HasDerivAt e₁ (w y*e₂ y) y)
    (d₂ : ∀ y ∈ Icc 0 c, HasDerivAt e₂ (w y*g y) y)
    (w₀ : ∀ y ∈ Icc 0 c, 0 ≤ w y) (g₀ : ∀ y ∈ Icc 0 c, 0 ≤ g y)
    (z₀ : 0 ≤ e₀ 0) (z₁ : 0 ≤ e₁ 0) (z₂ : 0 ≤ e₂ 0) : ∀ y ∈ Icc 0 c, 0 ≤ e₀ y := by
  have up : ∀ f f' : ℝ → ℝ, (∀ y ∈ Icc 0 c, HasDerivAt f (w y*f' y) y) →
      (∀ y ∈ Icc 0 c, 0 ≤ f' y) → 0 ≤ f 0 → ∀ y ∈ Icc 0 c, 0 ≤ f y :=
    fun f f' d p z y hy => z.trans (rises d (fun x hx => mul_nonneg
      (w₀ x (Ioo_subset_Icc_self hx)) (p x (Ioo_subset_Icc_self hx)))
      ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1)
  exact up e₀ e₁ d₀ (up e₁ e₂ d₁ (up e₂ g d₂ g₀ z₂) z₁) z₀

/-- First exit. `e₀` changes at a positive multiple of `e₁`, `e₁` at the same
multiple of `g`, and `g` is nonnegative wherever `e₀` is. If `e₀` starts
nonnegative and `e₁` positive, both keep their signs. -/
theorem stays {e₀ e₁ g w : ℝ → ℝ} {c : ℝ}
    (d₀ : ∀ y ∈ Icc 0 c, HasDerivAt e₀ (w y*e₁ y) y)
    (d₁ : ∀ y ∈ Icc 0 c, HasDerivAt e₁ (w y*g y) y)
    (w₀ : ∀ y ∈ Icc 0 c, 0 < w y) (keep : ∀ y ∈ Icc 0 c, 0 ≤ e₀ y → 0 ≤ g y)
    (z₀ : 0 ≤ e₀ 0) (z₁ : 0 < e₁ 0) : ∀ y ∈ Icc 0 c, 0 ≤ e₀ y ∧ 0 < e₁ y := by
  have pos : ∀ y ∈ Icc 0 c, 0 < e₁ y := by
    by_contra! h
    obtain ⟨y₀, hy₀, n₀⟩ := h
    have cl : IsClosed (Icc 0 c ∩ e₁ ⁻¹' Iic 0) :=
      (HasDerivAt.continuousOn d₁).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have bdd : BddBelow (Icc 0 c ∩ e₁ ⁻¹' Iic 0) := ⟨0, fun y hy => hy.1.1⟩
    have mZ := cl.csInf_mem ⟨y₀, hy₀, n₀⟩ bdd
    set m := sInf (Icc 0 c ∩ e₁ ⁻¹' Iic 0)
    have m₀ : 0 ≤ m := mZ.1.1
    have sub : Icc 0 m ⊆ Icc 0 c := Icc_subset_Icc_right mZ.1.2
    have below : ∀ y ∈ Ioo 0 m, 0 < e₁ y := fun y hy => by
      by_contra! k
      exact notMem_of_lt_csInf hy.2 bdd ⟨⟨hy.1.le, hy.2.le.trans mZ.1.2⟩, k⟩
    have up₀ := rises (fun y hy => d₀ y (sub hy)) (fun y hy => (mul_pos
      (w₀ y (sub (Ioo_subset_Icc_self hy))) (below y hy)).le)
    have up₁ := rises (fun y hy => d₁ y (sub hy)) (fun y hy => mul_nonneg
      (w₀ y (sub (Ioo_subset_Icc_self hy))).le (keep y (sub (Ioo_subset_Icc_self hy))
        (z₀.trans (up₀ ⟨le_rfl, m₀⟩ (Ioo_subset_Icc_self hy) hy.1.le))))
    have k : e₁ m ≤ 0 := mZ.2
    linarith [up₁ ⟨le_rfl, m₀⟩ ⟨m₀, le_rfl⟩ m₀]
  intro y hy
  exact ⟨z₀.trans (rises d₀ (fun x hx => (mul_pos (w₀ x (Ioo_subset_Icc_self hx))
    (pos x (Ioo_subset_Icc_self hx))).le) ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1), pos y hy⟩

/-- Four quantities, each changing at a positive multiple of the next, the last
nondecreasing. The first two vanish at the start, and the third starts positive
only when the last does. If the first is positive at `s`, it is positive at
every later time. -/
theorem passes {f₀ f₁ f₂ f₃ w : ℝ → ℝ} {s b : ℝ} (s₀ : 0 < s) (sb : s ≤ b)
    (d₀ : ∀ y ∈ Icc 0 b, HasDerivAt f₀ (w y*f₁ y) y)
    (d₁ : ∀ y ∈ Icc 0 b, HasDerivAt f₁ (w y*f₂ y) y)
    (d₂ : ∀ y ∈ Icc 0 b, HasDerivAt f₂ (w y*f₃ y) y)
    (w₀ : ∀ y ∈ Icc 0 b, 0 < w y) (m : MonotoneOn f₃ (Icc 0 b))
    (z₀ : f₀ 0 = 0) (z₁ : f₁ 0 = 0) (start : 0 < f₂ 0 → 0 < f₃ 0) (fs : 0 < f₀ s) :
    0 < f₀ b := by
  have slope_pos : ∀ {f f' : ℝ → ℝ} {v : ℝ}, 0 < v → v ≤ b →
      (∀ y ∈ Icc 0 b, HasDerivAt f (w y*f' y) y) → f 0 ≤ 0 → 0 < f v →
      ∃ p ∈ Ioo 0 v, 0 < f' p := by
    intro f f' v v₀ vb d z fv
    obtain ⟨p, hp, e⟩ := exists_hasDerivAt_eq_slope f (fun y => w y*f' y) v₀
      (HasDerivAt.continuousOn (fun y hy => d y ⟨hy.1, hy.2.trans vb⟩))
      (fun y hy => d y ⟨hy.1.le, hy.2.le.trans vb⟩)
    have k : 0 < w p*f' p := by
      rw [show w p*f' p = (f v - f 0)/(v - 0) from e]
      exact div_pos (by linarith) (by linarith)
    exact ⟨p, hp, pos_of_mul_pos_right k (w₀ p ⟨hp.1.le, hp.2.le.trans vb⟩).le⟩
  obtain ⟨p, hp, f₁p⟩ := slope_pos s₀ sb d₀ z₀.le fs
  have pb : p ≤ b := hp.2.le.trans sb
  obtain ⟨q', hq', f₂q'⟩ := slope_pos hp.1 pb d₁ z₁.le f₁p
  obtain ⟨r, q, r₀, rq, qp, f₃r, f₂q⟩ :
      ∃ r q, 0 ≤ r ∧ r ≤ q ∧ q ≤ p ∧ 0 < f₃ r ∧ 0 < f₂ q := by
    rcases le_or_gt (f₂ 0) 0 with u | u
    · obtain ⟨r, hr, f₃r⟩ := slope_pos hq'.1 (hq'.2.le.trans pb) d₂ u f₂q'
      exact ⟨r, q', hr.1.le, hr.2.le, hq'.2.le, f₃r, f₂q'⟩
    · exact ⟨0, 0, le_rfl, le_rfl, hp.1.le, start u, u⟩
  have rb : r ≤ b := rq.trans (qp.trans pb)
  have g₃ : ∀ y ∈ Icc r b, 0 < f₃ y := fun y hy =>
    f₃r.trans_le (m ⟨r₀, rb⟩ ⟨r₀.trans hy.1, hy.2⟩ hy.1)
  have m₂ := rises (fun y (hy : y ∈ Icc r b) => d₂ y ⟨r₀.trans hy.1, hy.2⟩) (fun y hy =>
    (mul_pos (w₀ y ⟨r₀.trans hy.1.le, hy.2.le⟩) (g₃ y (Ioo_subset_Icc_self hy))).le)
  have q₀ : 0 ≤ q := r₀.trans rq
  have g₂ : ∀ y ∈ Icc q b, 0 < f₂ y := fun y hy =>
    f₂q.trans_le (m₂ ⟨rq, qp.trans pb⟩ ⟨rq.trans hy.1, hy.2⟩ hy.1)
  have m₁ := rises (fun y (hy : y ∈ Icc q b) => d₁ y ⟨q₀.trans hy.1, hy.2⟩) (fun y hy =>
    (mul_pos (w₀ y ⟨q₀.trans hy.1.le, hy.2.le⟩) (g₂ y (Ioo_subset_Icc_self hy))).le)
  have g₁ : ∀ y ∈ Icc p b, 0 < f₁ y := fun y hy =>
    f₁p.trans_le (m₁ ⟨qp, pb⟩ ⟨qp.trans hy.1, hy.2⟩ hy.1)
  have m₀ := rises (fun y (hy : y ∈ Icc p b) => d₀ y ⟨hp.1.le.trans hy.1, hy.2⟩) (fun y hy =>
    (mul_pos (w₀ y ⟨hp.1.le.trans hy.1.le, hy.2.le⟩) (g₁ y (Ioo_subset_Icc_self hy))).le)
  exact fs.trans_le (m₀ ⟨hp.2.le, sb⟩ ⟨pb, le_rfl⟩ sb)

/-- If `0 ≤ q₁ ≤ q₂` and the gap `a - q` is nonnegative and grows, so does the
gap between the cubes. -/
theorem cubes_spread {a₁ a₂ q₁ q₂ : ℝ} (q₀ : 0 ≤ q₁) (q : q₁ ≤ q₂) (g₀ : 0 ≤ a₁ - q₁)
    (g : a₁ - q₁ ≤ a₂ - q₂) : a₁^3 - q₁^3 ≤ a₂^3 - q₂^3 := by
  have a₀ : 0 ≤ a₁ := by linarith
  have aa : a₁ ≤ a₂ := by linarith
  have h₁ := pow_le_pow_left₀ a₀ aa 2
  have h₂ := mul_le_mul aa q q₀ (a₀.trans aa)
  have h₃ := pow_le_pow_left₀ q₀ q 2
  have e₁ : a₁^3 - q₁^3 = (a₁ - q₁)*(a₁^2 + a₁*q₁ + q₁^2) := by ring
  have e₂ : a₂^3 - q₂^3 = (a₂ - q₂)*(a₂^2 + a₂*q₂ + q₂^2) := by ring
  rw [e₁, e₂]
  exact mul_le_mul g (by linarith)
    (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg a₀ q₀)) (sq_nonneg _)) (g₀.trans g)

/-! ## Polynomials as coefficient lists -/

/-- The polynomial with coefficients `l`, lowest degree first. -/
def poly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x*poly l x

/-- The coefficients `k c₀, (k+1) c₁, …`. -/
def scaled : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: l => (k*c) :: scaled (k+1) l

/-- The coefficients of the derivative. -/
def slope : List ℝ → List ℝ
  | [] => []
  | _ :: l => scaled 1 l

theorem poly_shift (l : List ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => x^(k+1)*poly l x) (x^k*poly (scaled (k+1) l) x) x := by
  induction l generalizing k with
  | nil =>
    simp only [poly, scaled, mul_zero]
    exact hasDerivAt_const x 0
  | cons c l ih =>
    have e : (fun x => x^(k+1)*poly (c :: l) x) =
        fun x => c*x^(k+1) + x^(k+1+1)*poly l x := by
      funext y
      simp only [poly]
      ring
    rw [e]
    refine (((hasDerivAt_pow (k+1) x).const_mul c).add (ih (k+1))).congr_deriv ?_
    simp only [scaled, poly, Nat.add_sub_cancel]
    push_cast
    ring

/-- The derivative of a polynomial has the coefficients `slope l`. -/
theorem poly_slope (l : List ℝ) (x : ℝ) : HasDerivAt (poly l) (poly (slope l) x) x := by
  cases l with
  | nil =>
    have e : poly [] = fun _ => 0 := by
      funext y
      simp only [poly]
    rw [e]
    simpa only [slope, poly] using hasDerivAt_const x (0:ℝ)
  | cons c l =>
    have e : poly (c :: l) = fun x => c + x^(0+1)*poly l x := by
      funext y
      simp only [poly]
      ring
    rw [e]
    refine ((poly_shift l 0 x).const_add c).congr_deriv ?_
    simp only [slope, pow_zero, one_mul, zero_add]

/-- Polynomials with nonnegative coefficients increase and are nonnegative on
`[0, ∞)`. -/
theorem poly_up : ∀ l : List ℝ, (∀ c ∈ l, 0 ≤ c) →
    MonotoneOn (poly l) (Ici 0) ∧ ∀ x, 0 ≤ x → 0 ≤ poly l x
  | [], _ => ⟨fun _ _ _ _ _ => by simp [poly], fun _ _ => by simp [poly]⟩
  | c :: l, h => by
    obtain ⟨m, p⟩ := poly_up l (fun d hd => h d (by simp [hd]))
    have c₀ : 0 ≤ c := h c (by simp)
    refine ⟨fun x hx y hy xy => ?_, fun x hx => ?_⟩
    · show c + x*poly l x ≤ c + y*poly l y
      have := mul_le_mul xy (m hx hy xy) (p x hx) (le_trans hx xy)
      linarith
    · show 0 ≤ c + x*poly l x
      have := mul_nonneg hx (p x hx)
      linarith

/-- A polynomial whose derivative is nonnegative on `(u, v)` increases on `[u, v]`. -/
theorem poly_rises {l : List ℝ} {u v : ℝ} (p : ∀ x ∈ Ioo u v, 0 ≤ poly (slope l) x) :
    MonotoneOn (poly l) (Icc u v) :=
  rises (fun x _ => poly_slope l x) p

/-! ## Mesh certificates -/

/-- A finite certificate that `N ≤ P` on an interval: at each node, `N` is at
most the value of `P` at the previous node. -/
def Mesh (P N : ℝ → ℝ) : ℝ → List ℝ → Prop
  | u, [] => N u ≤ P u
  | u, v :: l => u ≤ v ∧ N v ≤ P u ∧ Mesh P N v l

/-- The last node. -/
def Mesh.last : ℝ → List ℝ → ℝ
  | u, [] => u
  | _, v :: l => Mesh.last v l

/-- If `P` and `N` increase on `[0, ∞)`, a mesh certificate gives `N ≤ P`
between its first and last nodes. -/
theorem Mesh.holds {P N : ℝ → ℝ} (hP : MonotoneOn P (Ici 0)) (hN : MonotoneOn N (Ici 0)) :
    ∀ (l : List ℝ) (u : ℝ), 0 ≤ u → Mesh P N u l → ∀ x ∈ Icc u (Mesh.last u l), N x ≤ P x
  | [], u, _, h, x, hx => by
    simp only [Mesh.last] at hx
    simp only [Mesh] at h
    rwa [le_antisymm hx.2 hx.1]
  | v :: l, u, u₀, h, x, hx => by
    simp only [Mesh.last] at hx
    simp only [Mesh] at h
    obtain ⟨uv, nv, h'⟩ := h
    rcases le_or_gt x v with xv | xv
    · have x₀ : 0 ≤ x := u₀.trans hx.1
      calc N x ≤ N v := hN x₀ (u₀.trans uv) xv
        _ ≤ P u := nv
        _ ≤ P x := hP u₀ x₀ hx.1
    · exact Mesh.holds hP hN l v (u₀.trans uv) h' x ⟨xv.le, hx.2⟩

/-! ## Flat histories in light units -/

/-- A spatially flat expanding history of the example in light units, on the
label interval `[0, b]`: light time `X`, proper time `T`, scale `a`, the rate
`R = π a² H`, a positive rate `w` of the label, the coupling `K = κπ²` and the
vacuum term `L = Λπ²`. Against light time, `T` has slope `a`, `a` has slope `R`
and `R` has slope `3K/25 + 2La³/3`; the matter weight `18/25` enters through
`3K/25 = K·(18/25)/6`. -/
structure Flat (X T a R w : ℝ → ℝ) (K L b : ℝ) : Prop where
  dX : ∀ y ∈ Icc 0 b, HasDerivAt X (w y) y
  dT : ∀ y ∈ Icc 0 b, HasDerivAt T (w y*a y) y
  da : ∀ y ∈ Icc 0 b, HasDerivAt a (w y*R y) y
  dR : ∀ y ∈ Icc 0 b, HasDerivAt R (w y*(3*K/25 + 2*L/3*a y^3)) y
  rate : ∀ y ∈ Icc 0 b, 0 < w y
  rise : ∀ y ∈ Icc 0 b, 0 < R y
  X0 : X 0 = 0
  T0 : T 0 = 0
  a0 : a 0 = 1
  launch : 3*R 0^2 = K + L

namespace Flat
variable {X T a R w : ℝ → ℝ} {K L b : ℝ}

theorem along (U : Flat X T a R w K L b) (l : List ℝ) {y : ℝ} (hy : y ∈ Icc 0 b) :
    HasDerivAt (fun y => poly l (X y)) (w y*poly (slope l) (X y)) y :=
  ((poly_slope l (X y)).comp y (U.dX y hy)).congr_deriv (mul_comm _ _)

theorem scale_mono (U : Flat X T a R w K L b) : MonotoneOn a (Icc 0 b) :=
  rises U.da (fun y hy => (mul_pos (U.rate y (Ioo_subset_Icc_self hy))
    (U.rise y (Ioo_subset_Icc_self hy))).le)

theorem light_mono (U : Flat X T a R w K L b) : StrictMonoOn X (Icc 0 b) :=
  rises_strict U.dX (fun y hy => U.rate y (Ioo_subset_Icc_self hy))

theorem one_le (U : Flat X T a R w K L b) {y : ℝ} (hy : y ∈ Icc 0 b) : 1 ≤ a y := by
  have k := U.scale_mono ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  rwa [U.a0] at k

theorem light_nonneg (U : Flat X T a R w K L b) {y : ℝ} (hy : y ∈ Icc 0 b) : 0 ≤ X y := by
  have k := U.light_mono.monotoneOn ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  rwa [U.X0] at k

/-- The two light readings order the events inside the label interval. -/
theorem order (U : Flat X T a R w K L b) {s : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Xb : X b = 2/3) : 0 < s ∧ s < b := by
  refine ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩
  · rintro rfl
    rw [U.X0] at Xs
    norm_num at Xs
  · rintro rfl
    rw [Xs] at Xb
    norm_num at Xb

/-- Proper time against the cubic `x + R(0)x²/2 + Kx³/50 + (2L/3)S(x)`, where
`L(a³ - S'''(X))` keeps the sign of `ε`. -/
theorem compare (U : Flat X T a R w K L b) {c ε : ℝ} (hc : c ∈ Icc 0 b) (S : List ℝ)
    (S0 : poly S 0 = 0) (S1 : poly (slope S) 0 = 0) (S2 : poly (slope (slope S)) 0 = 0)
    (side : ∀ y ∈ Icc 0 c, 0 ≤ ε*(L*(a y^3 - poly (slope (slope (slope S))) (X y)))) :
    0 ≤ ε*(T c - (X c + R 0/2*X c^2 + K/50*X c^3) - 2*L/3*poly S (X c)) := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  set G : List ℝ := [0, 1, R 0/2, K/50] with hG
  have G0 : ∀ x, poly G x = x + R 0/2*x^2 + K/50*x^3 := fun x => by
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
  have G3 : ∀ x, poly (slope (slope (slope G))) x = 3*K/25 := fun x => by
    simp only [hG, poly, slope, scaled]
    push_cast
    ring
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => ε*(T y - poly G (X y) - 2*L/3*poly S (X y)))
      (w y*(ε*(a y - poly (slope G) (X y) - 2*L/3*poly (slope S) (X y)))) y := fun y hy =>
    ((((U.dT y (sub hy)).sub (U.along G (sub hy))).sub
      ((U.along S (sub hy)).const_mul (2*L/3))).const_mul ε).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(a y - poly (slope G) (X y) - 2*L/3*poly (slope S) (X y)))
      (w y*(ε*(R y - poly (slope (slope G)) (X y) - 2*L/3*poly (slope (slope S)) (X y)))) y :=
    fun y hy => ((((U.da y (sub hy)).sub (U.along (slope G) (sub hy))).sub
      ((U.along (slope S) (sub hy)).const_mul (2*L/3))).const_mul ε).congr_deriv (by ring)
  have d₂ : ∀ y ∈ Icc 0 c, HasDerivAt
      (fun y => ε*(R y - poly (slope (slope G)) (X y) - 2*L/3*poly (slope (slope S)) (X y)))
      (w y*(ε*(3*K/25 + 2*L/3*a y^3 - poly (slope (slope (slope G))) (X y) -
        2*L/3*poly (slope (slope (slope S))) (X y)))) y :=
    fun y hy => ((((U.dR y (sub hy)).sub (U.along (slope (slope G)) (sub hy))).sub
      ((U.along (slope (slope S)) (sub hy)).const_mul (2*L/3))).const_mul ε).congr_deriv
      (by ring)
  have k := triple d₀ d₁ d₂ (fun y hy => (U.rate y (sub hy)).le)
    (fun y hy => by
      have := side y hy
      rw [G3]
      linarith)
    (by simp only [U.X0, U.T0, G0, S0]; norm_num)
    (by simp only [U.X0, U.a0, G1, S1]; norm_num)
    (by simp only [U.X0, G2, S2]; norm_num)
    c ⟨hc.1, le_rfl⟩
  simpa only [G0] using k

/-- A lower barrier: while `β''(X)` stays below the slope of `R`, the scale stays
above `β(X)` and the gap grows. -/
theorem lower (U : Flat X T a R w K L b) {c : ℝ} (hc : c ∈ Icc 0 b) {β : List ℝ}
    (β0 : poly β 0 = 1) (β1 : poly (slope β) 0 ≤ R 0)
    (push : ∀ y ∈ Icc 0 c, poly (slope (slope β)) (X y) ≤ 3*K/25 + 2*L/3*a y^3) :
    MonotoneOn (fun y => a y - poly β (X y)) (Icc 0 c) ∧
      ∀ y ∈ Icc 0 c, 0 ≤ a y - poly β (X y) := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => R y - poly (slope β) (X y))
      (w y*(3*K/25 + 2*L/3*a y^3 - poly (slope (slope β)) (X y))) y := fun y hy =>
    ((U.dR y (sub hy)).sub (U.along (slope β) (sub hy))).congr_deriv (by ring)
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => a y - poly β (X y))
      (w y*(R y - poly (slope β) (X y))) y := fun y hy =>
    ((U.da y (sub hy)).sub (U.along β (sub hy))).congr_deriv (by ring)
  have m₁ := rises d₁ (fun y hy => mul_nonneg (U.rate y (sub (Ioo_subset_Icc_self hy))).le
    (sub_nonneg.mpr (push y (Ioo_subset_Icc_self hy))))
  have p₁ : ∀ y ∈ Icc 0 c, 0 ≤ R y - poly (slope β) (X y) := fun y hy => by
    have k := m₁ ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
    simp only [U.X0] at k
    linarith
  have m₀ := rises d₀ (fun y hy => mul_nonneg (U.rate y (sub (Ioo_subset_Icc_self hy))).le
    (p₁ y (Ioo_subset_Icc_self hy)))
  refine ⟨m₀, fun y hy => ?_⟩
  have k := m₀ ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1
  simp only [U.X0, U.a0, β0, sub_self] at k
  exact k

/-- An upper barrier: if `β''(X)` stays above the slope of `R` wherever the scale
is below `β(X)`, the scale stays below `β(X)` and the gap grows. -/
theorem upper (U : Flat X T a R w K L b) {c : ℝ} (hc : c ∈ Icc 0 b) {β : List ℝ}
    (β0 : poly β 0 = 1) (β1 : R 0 < poly (slope β) 0)
    (push : ∀ y ∈ Icc 0 c, a y ≤ poly β (X y) →
      3*K/25 + 2*L/3*a y^3 ≤ poly (slope (slope β)) (X y)) :
    MonotoneOn (fun y => poly β (X y) - a y) (Icc 0 c) ∧
      ∀ y ∈ Icc 0 c, 0 ≤ poly β (X y) - a y := by
  have sub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
  have d₀ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => poly β (X y) - a y)
      (w y*(poly (slope β) (X y) - R y)) y := fun y hy =>
    ((U.along β (sub hy)).sub (U.da y (sub hy))).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => poly (slope β) (X y) - R y)
      (w y*(poly (slope (slope β)) (X y) - (3*K/25 + 2*L/3*a y^3))) y := fun y hy =>
    ((U.along (slope β) (sub hy)).sub (U.dR y (sub hy))).congr_deriv (by ring)
  have k := stays d₀ d₁ (fun y hy => U.rate y (sub hy))
    (fun y hy e => sub_nonneg.mpr (push y hy (sub_nonneg.mp e)))
    (by simp [U.X0, U.a0, β0]) (by simp only [U.X0]; linarith)
  exact ⟨rises d₀ (fun y hy => mul_nonneg (U.rate y (sub (Ioo_subset_Icc_self hy))).le
    (k y (Ioo_subset_Icc_self hy)).2.le), fun y hy => (k y hy).1⟩

/-- Above an increasing lower barrier, the gap between the cubes grows. -/
theorem cubes_lower (U : Flat X T a R w K L b) {β : List ℝ} {k e : ℝ} (k₀ : 0 ≤ k)
    (βm : MonotoneOn (poly β) (Icc 0 e)) (β0 : poly β 0 = 1)
    (Xd : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 e)
    (gm : MonotoneOn (fun y => a y - poly β (X y)) (Icc 0 b))
    (g₀ : ∀ y ∈ Icc 0 b, 0 ≤ a y - poly β (X y)) :
    MonotoneOn (fun y => k*(a y^3 - poly β (X y)^3)) (Icc 0 b) := by
  intro y₁ h₁ y₂ h₂ le
  have q₀ : 0 ≤ poly β (X y₁) := by
    have m := βm ⟨le_rfl, (Xd y₁ h₁).1.trans (Xd y₁ h₁).2⟩ (Xd y₁ h₁) (Xd y₁ h₁).1
    rw [β0] at m
    linarith
  exact mul_le_mul_of_nonneg_left (cubes_spread q₀ (βm (Xd y₁ h₁) (Xd y₂ h₂)
    (U.light_mono.monotoneOn h₁ h₂ le)) (g₀ y₁ h₁) (gm h₁ h₂ le)) k₀

/-- Below an upper barrier, the gap between the cubes shrinks. -/
theorem cubes_upper (U : Flat X T a R w K L b) {β : List ℝ} {k : ℝ} (k₀ : k ≤ 0)
    (gm : MonotoneOn (fun y => poly β (X y) - a y) (Icc 0 b))
    (g₀ : ∀ y ∈ Icc 0 b, 0 ≤ poly β (X y) - a y) :
    MonotoneOn (fun y => k*(a y^3 - poly β (X y)^3)) (Icc 0 b) := by
  intro y₁ h₁ y₂ h₂ le
  have c := cubes_spread (by linarith [U.one_le h₁]) (U.scale_mono h₁ h₂ le) (g₀ y₁ h₁)
    (gm h₁ h₂ le)
  have d := mul_le_mul_of_nonpos_left c k₀
  show k*(a y₁^3 - poly β (X y₁)^3) ≤ k*(a y₂^3 - poly β (X y₂)^3)
  linarith

/-- The chain of differences with a gap polynomial `ψ` whose third derivative is
`(2/3)β³ + c₃`. If `εL(a³ - β(X)³)` does not decrease, the start condition holds
and the fit at the first event has the sign `ε`, then every later event has it
too, against the calibrated cubic `X + 5X²/2 + 3X³/2`. -/
theorem track_to (U : Flat X T a R w K L b) {s ε c₂ c₃ : ℝ} {β ψ : List ℝ}
    (hs : s ∈ Icc 0 b) (Xs : X s = 1/3) (Ts : T s = 2/3)
    (β0 : poly β 0 = 1) (ψ0 : poly ψ 0 = 0) (ψ1 : poly (slope ψ) 0 = 0)
    (ψ2 : poly (slope (slope ψ)) 0 = c₂)
    (ψ3 : ∀ x, poly (slope (slope (slope ψ))) x = 2/3*poly β x^3 + c₃)
    (mono : MonotoneOn (fun y => ε*L*(a y^3 - poly β (X y)^3)) (Icc 0 b))
    (start : 0 < ε*(R 0 - 5 - L*c₂) → 0 < ε*(3*K/25 - 9 - L*c₃))
    (fit : 0 < ε*(-(L*poly ψ (1/3)))) :
    0 < ε*(T b - (X b + 5/2*X b^2 + 3/2*X b^3) - L*poly ψ (X b)) := by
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
  have e₃ : ∀ y, ε*(3*K/25 + 2*L/3*a y^3 - poly (slope (slope (slope G))) (X y) -
      L*poly (slope (slope (slope ψ))) (X y)) =
      ε*(3*K/25 - 9 - L*c₃) + 2/3*(ε*L*(a y^3 - poly β (X y)^3)) := fun y => by
    rw [G3, ψ3]
    ring
  have d₀ : ∀ y ∈ Icc 0 b, HasDerivAt (fun y => ε*(T y - poly G (X y) - L*poly ψ (X y)))
      (w y*(ε*(a y - poly (slope G) (X y) - L*poly (slope ψ) (X y)))) y := fun y hy =>
    ((((U.dT y hy).sub (U.along G hy)).sub ((U.along ψ hy).const_mul L)).const_mul
      ε).congr_deriv (by ring)
  have d₁ : ∀ y ∈ Icc 0 b, HasDerivAt
      (fun y => ε*(a y - poly (slope G) (X y) - L*poly (slope ψ) (X y)))
      (w y*(ε*(R y - poly (slope (slope G)) (X y) - L*poly (slope (slope ψ)) (X y)))) y :=
    fun y hy => ((((U.da y hy).sub (U.along (slope G) hy)).sub
      ((U.along (slope ψ) hy).const_mul L)).const_mul ε).congr_deriv (by ring)
  have d₂ : ∀ y ∈ Icc 0 b, HasDerivAt
      (fun y => ε*(R y - poly (slope (slope G)) (X y) - L*poly (slope (slope ψ)) (X y)))
      (w y*(ε*(3*K/25 + 2*L/3*a y^3 - poly (slope (slope (slope G))) (X y) -
        L*poly (slope (slope (slope ψ))) (X y)))) y :=
    fun y hy => ((((U.dR y hy).sub (U.along (slope (slope G)) hy)).sub
      ((U.along (slope (slope ψ)) hy).const_mul L)).const_mul ε).congr_deriv (by ring)
  have k := passes s₀ hs.2 d₀ d₁ d₂ U.rate
    (fun y₁ h₁ y₂ h₂ le => by
      have m : ε*L*(a y₁^3 - poly β (X y₁)^3) ≤ ε*L*(a y₂^3 - poly β (X y₂)^3) :=
        mono h₁ h₂ le
      simp only [e₃]
      linarith)
    (by simp [U.X0, U.T0, G0, ψ0])
    (by simp [U.X0, U.a0, G1, ψ1])
    (fun p => by
      simp only [U.X0, G2, ψ2] at p
      simp only [G3, ψ3, U.X0, U.a0, β0]
      have := start p
      linarith)
    (by
      simp only [Xs, Ts, Gs]
      linarith)
  rw [Gx] at k
  exact k

/-- `track_to` at the second event, where light time is `2/3` and the calibrated
cubic is `20/9`. -/
theorem track (U : Flat X T a R w K L b) {s ε c₂ c₃ : ℝ} {β ψ : List ℝ}
    (hs : s ∈ Icc 0 b) (Xs : X s = 1/3) (Ts : T s = 2/3) (Xb : X b = 2/3)
    (β0 : poly β 0 = 1) (ψ0 : poly ψ 0 = 0) (ψ1 : poly (slope ψ) 0 = 0)
    (ψ2 : poly (slope (slope ψ)) 0 = c₂)
    (ψ3 : ∀ x, poly (slope (slope (slope ψ))) x = 2/3*poly β x^3 + c₃)
    (mono : MonotoneOn (fun y => ε*L*(a y^3 - poly β (X y)^3)) (Icc 0 b))
    (start : 0 < ε*(R 0 - 5 - L*c₂) → 0 < ε*(3*K/25 - 9 - L*c₃))
    (fit : 0 < ε*(-(L*poly ψ (1/3)))) :
    0 < ε*(T b - 20/9 - L*poly ψ (2/3)) := by
  have k := U.track_to hs Xs Ts β0 ψ0 ψ1 ψ2 ψ3 mono start fit
  have e : (2/3:ℝ) + 5/2*(2/3)^2 + 3/2*(2/3)^3 = 20/9 := by norm_num
  rw [Xb, e] at k
  exact k

end Flat

/-! ## The polynomials of the example -/

theorem cube_one (x : ℝ) : poly (slope (slope (slope [0, 0, 0, 1/6]))) x = 1 := by
  norm_num [poly, slope, scaled]

theorem cube_zero : poly [0, 0, 0, 1/6] 0 = 0 ∧ poly (slope [0, 0, 0, 1/6]) 0 = 0 ∧
    poly (slope (slope [0, 0, 0, 1/6])) 0 = 0 := by
  norm_num [poly, slope, scaled]

theorem cube_one_third : poly [0, 0, 0, 1/6] (1/3) = 1/162 := by
  norm_num [poly]

theorem cube_216 (x : ℝ) : poly (slope (slope (slope [0, 0, 0, 36]))) x = 216 := by
  norm_num [poly, slope, scaled]

theorem cube_216_zero : poly [0, 0, 0, 36] 0 = 0 ∧ poly (slope [0, 0, 0, 36]) 0 = 0 ∧
    poly (slope (slope [0, 0, 0, 36])) 0 = 0 := by
  norm_num [poly, slope, scaled]

theorem cube_216_third : poly [0, 0, 0, 36] (1/3) = 4/3 := by
  norm_num [poly]

/-- The bootstrap roof on the first stretch when `Λ > 0`. -/
def posBoot : List ℝ := [1, 5, 23/4]

/-- The triple antiderivative of `posBoot³`. -/
def posBootCube : List ℝ :=
  [0, 0, 0, 1/6, 5/8, 123/80, 119/48, 2829/1120, 2645/1792, 12167/32256]

/-- The floor when `Λ > 0`. -/
def posFloor : List ℝ := [1, 497/100, 89/20]

/-- The gap polynomial of the floor when `Λ > 0`. -/
def posFloorGap : List ℝ :=
  [0, 0, -97029/1000000, -569783/22500000, 497/1200, 291509/300000, 255462473/180000000,
    25944301/21000000, 562391/960000, 704969/6048000]

/-- The roof when `Λ > 0`. -/
def posRoof : List ℝ := [1, 5, 23/5, 0, 0, 187/50]

/-- The gap polynomial of the roof when `Λ > 0`. -/
def posRoofGap : List ℝ :=
  [0, 0, -49199/500000, -481213/18000000, 5/12, 74/75, 263/180, 3404/2625, 5477/8400,
    6548/23625, 3553/10000, 391/1125, 8993/75000, 3179/195000, 34969/546000,
    804287/17062500, 0, 0, 384659/54000000]

/-- The bootstrap roof on the first stretch when `Λ < 0`. -/
def negBoot : List ℝ := [1, 611/100, 673/100]

/-- The triple antiderivative of `negBoot³`. -/
def negBootCube : List ℝ :=
  [0, 0, 0, 1/6, 611/800, 440621/200000, 474820931/120000000, 296537933/70000000,
    276739619/112000000, 304821217/504000000]

/-- The roof when `Λ < 0`. -/
def negRoof : List ℝ := [1, 5027/1000, 911/200]

/-- The gap polynomial of the roof when `Λ < 0`. -/
def negRoofGap : List ℝ :=
  [0, 0, -197297/2000000, -1227019/45000000, 5027/12000, 29825729/30000000,
    264423864683/180000000000, 27171239119/21000000000, 4172012867/6720000000,
    756058031/6048000000]

/-- The floor when `Λ < 0`. -/
def negFloor : List ℝ := [1, 5, 109/25, 0, 0, -31/10]

/-- The gap polynomial of the floor when `Λ < 0`. -/
def negFloorGap : List ℝ :=
  [0, 0, -194407/2000000, -231839/9000000, 5/12, 367/375, 1279/900, 80006/65625,
    22987/42000, -39524/2953125, -8711/30000, -3379/12375, -368311/4125000, 961/85800,
    961/21840, 104749/3412500, 0, 0, -29791/7344000]

theorem posBoot_eq (x : ℝ) : poly posBoot x = 1 + 5*x + 23/4*x^2 := by
  simp only [posBoot, poly]
  ring

theorem posBoot_slope : poly (slope posBoot) 0 = 5 := by
  norm_num [posBoot, poly, slope, scaled]

theorem posBoot_bend (x : ℝ) : poly (slope (slope posBoot)) x = 23/2 := by
  norm_num [posBoot, poly, slope, scaled]

theorem posBootCube_eq (x : ℝ) :
    poly (slope (slope (slope posBootCube))) x = poly posBoot x^3 := by
  simp only [posBootCube, posBoot, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem posBootCube_zero : poly posBootCube 0 = 0 ∧ poly (slope posBootCube) 0 = 0 ∧
    poly (slope (slope posBootCube)) 0 = 0 := by
  norm_num [posBootCube, poly, slope, scaled]

theorem posBootCube_third : poly posBootCube (1/3) = 79412377/3174474240 := by
  norm_num [posBootCube, poly]

theorem posFloor_slope : poly (slope posFloor) 0 = 497/100 := by
  norm_num [posFloor, poly, slope, scaled]

theorem posFloor_bend (x : ℝ) : poly (slope (slope posFloor)) x = 89/10 := by
  norm_num [posFloor, poly, slope, scaled]

theorem posFloor_mono : MonotoneOn (poly posFloor) (Icc 0 (2/3)) :=
  (poly_up posFloor (by norm_num [posFloor])).1.mono Icc_subset_Ici_self

theorem posFloorGap_zero : poly posFloorGap 0 = 0 ∧ poly (slope posFloorGap) 0 = 0 ∧
    poly (slope (slope posFloorGap)) 0 = -97029/500000 := by
  norm_num [posFloorGap, poly, slope, scaled]

theorem posFloorGap_bend (x : ℝ) : poly (slope (slope (slope posFloorGap))) x =
    2/3*poly posFloor x^3 + -1023261/1250000 := by
  simp only [posFloorGap, posFloor, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem posFloorGap_third : poly posFloorGap (1/3) < 0 := by
  norm_num [posFloorGap, poly]

theorem posFloorGap_two : 19/50 < poly posFloorGap (2/3) := by
  norm_num [posFloorGap, poly]

theorem posRoof_eq (x : ℝ) : poly posRoof x = 1 + 5*x + 23/5*x^2 + 187/50*x^5 := by
  simp only [posRoof, poly]
  ring

theorem posRoof_slope : poly (slope posRoof) 0 = 5 := by
  norm_num [posRoof, poly, slope, scaled]

theorem posRoof_bend (x : ℝ) : poly (slope (slope posRoof)) x = 46/5 + 374/5*x^3 := by
  simp only [posRoof, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem posRoofGap_zero : poly posRoofGap 0 = 0 ∧ poly (slope posRoofGap) 0 = 0 ∧
    poly (slope (slope posRoofGap)) 0 = -49199/250000 := by
  norm_num [posRoofGap, poly, slope, scaled]

theorem posRoofGap_bend (x : ℝ) : poly (slope (slope (slope posRoofGap))) x =
    2/3*poly posRoof x^3 + -827071/1000000 := by
  simp only [posRoofGap, posRoof, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem posRoofGap_third : 0 < poly posRoofGap (1/3) := by
  norm_num [posRoofGap, poly]

theorem posRoofGap_two : poly posRoofGap (2/3) < 41/100 := by
  norm_num [posRoofGap, poly]

/-- The roof mesh when `Λ > 0`: `p'' ≥ 9 + (2p³/3 - 3/25)/10` for the roof `p`. -/
theorem posRoof_mesh : Mesh (fun x => 46/5 + 374/5*x^3)
    (fun x => 9 + (2/3*(1 + 5*x + 23/5*x^2 + 187/50*x^5)^3 - 3/25)/10) 0
    [1/12, 3/32, 5/48, 11/96, 23/192, 1/8, 25/192, 13/96, 9/64, 7/48, 29/192, 5/32, 31/192,
      1/6, 17/96, 3/16, 19/96, 5/24, 7/32, 11/48, 1/4, 13/48, 7/24, 5/16, 1/3, 3/8, 5/12,
      11/24, 1/2, 13/24, 9/16, 7/12, 29/48, 5/8, 61/96, 31/48, 21/32, 127/192, 2/3] := by
  norm_num [Mesh]

theorem posRoof_holds {x : ℝ} (hx : x ∈ Icc (0:ℝ) (2/3)) :
    9 + (2/3*(1 + 5*x + 23/5*x^2 + 187/50*x^5)^3 - 3/25)/10 ≤ 46/5 + 374/5*x^3 := by
  have hP : MonotoneOn (fun x : ℝ => 46/5 + 374/5*x^3) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show 46/5 + 374/5*u^3 ≤ 46/5 + 374/5*v^3
    gcongr
  have hN : MonotoneOn
      (fun x : ℝ => 9 + (2/3*(1 + 5*x + 23/5*x^2 + 187/50*x^5)^3 - 3/25)/10) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show 9 + (2/3*(1 + 5*u + 23/5*u^2 + 187/50*u^5)^3 - 3/25)/10 ≤
      9 + (2/3*(1 + 5*v + 23/5*v^2 + 187/50*v^5)^3 - 3/25)/10
    gcongr
  have h := Mesh.holds hP hN _ 0 le_rfl posRoof_mesh x
  simp only [Mesh.last] at h
  exact h hx

theorem negBoot_slope : poly (slope negBoot) 0 = 611/100 := by
  norm_num [negBoot, poly, slope, scaled]

theorem negBoot_bend (x : ℝ) : poly (slope (slope negBoot)) x = 673/50 := by
  norm_num [negBoot, poly, slope, scaled]

theorem negBootCube_eq (x : ℝ) :
    poly (slope (slope (slope negBootCube))) x = poly negBoot x^3 := by
  simp only [negBootCube, negBoot, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem negBootCube_zero : poly negBootCube 0 = 0 ∧ poly (slope negBootCube) 0 = 0 ∧
    poly (slope (slope negBootCube)) 0 = 0 := by
  norm_num [negBootCube, poly, slope, scaled]

theorem negBootCube_third : poly negBootCube (1/3) = 3218147062273/99202320000000 := by
  norm_num [negBootCube, poly]

theorem negRoof_eq (x : ℝ) : poly negRoof x = 1 + 5027/1000*x + 911/200*x^2 := by
  simp only [negRoof, poly]
  ring

theorem negRoof_slope : poly (slope negRoof) 0 = 5027/1000 := by
  norm_num [negRoof, poly, slope, scaled]

theorem negRoof_bend (x : ℝ) : poly (slope (slope negRoof)) x = 911/100 := by
  norm_num [negRoof, poly, slope, scaled]

theorem negRoofGap_zero : poly negRoofGap 0 = 0 ∧ poly (slope negRoofGap) 0 = 0 ∧
    poly (slope (slope negRoofGap)) 0 = -197297/1000000 := by
  norm_num [negRoofGap, poly, slope, scaled]

theorem negRoofGap_bend (x : ℝ) : poly (slope (slope (slope negRoofGap))) x =
    2/3*poly negRoof x^3 + -2075673/2500000 := by
  simp only [negRoofGap, negRoof, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem negRoofGap_third : 0 < poly negRoofGap (1/3) := by
  norm_num [negRoofGap, poly]

theorem negRoofGap_two : poly negRoofGap (2/3) < 2/5 := by
  norm_num [negRoofGap, poly]

theorem negFloor_slope : poly (slope negFloor) 0 = 5 := by
  norm_num [negFloor, poly, slope, scaled]

theorem negFloor_slope_eq (x : ℝ) : poly (slope negFloor) x = 5 + 218/25*x - 31/2*x^4 := by
  simp only [negFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negFloor_bend (x : ℝ) : poly (slope (slope negFloor)) x = 218/25 - 62*x^3 := by
  simp only [negFloor, poly, slope, scaled, Nat.cast_one, Nat.cast_add]
  ring

theorem negFloor_mono : MonotoneOn (poly negFloor) (Icc 0 (2/3)) := by
  refine poly_rises (fun x hx => ?_)
  rw [negFloor_slope_eq]
  have h4 := pow_le_pow_left₀ hx.1.le hx.2.le 4
  norm_num at h4
  linarith [hx.1]

theorem negFloorGap_zero : poly negFloorGap 0 = 0 ∧ poly (slope negFloorGap) 0 = 0 ∧
    poly (slope (slope negFloorGap)) 0 = -194407/1000000 := by
  norm_num [negFloorGap, poly, slope, scaled]

theorem negFloorGap_bend (x : ℝ) : poly (slope (slope (slope negFloorGap))) x =
    2/3*poly negFloor x^3 + -410613/500000 := by
  simp only [negFloorGap, negFloor, poly, slope, scaled, Nat.cast_one,
    Nat.cast_add]
  ring

theorem negFloorGap_third : poly negFloorGap (1/3) < 0 := by
  norm_num [negFloorGap, poly]

theorem negFloorGap_two : 9/25 < poly negFloorGap (2/3) := by
  norm_num [negFloorGap, poly]

/-- The floor mesh when `Λ < 0`: `9 - q'' ≥ p³/15` for the floor `q` and the
roof `p`. -/
theorem negFloor_mesh : Mesh (fun x => 7/25 + 62*x^3)
    (fun x => (1 + 5027/1000*x + 911/200*x^2)^3/15) 0
    [1/12, 5/48, 1/8, 13/96, 7/48, 5/32, 1/6, 17/96, 3/16, 19/96, 5/24, 7/32, 11/48, 23/96,
      1/4, 25/96, 13/48, 9/32, 7/24, 29/96, 31/96, 11/32, 35/96, 37/96, 13/32, 41/96, 43/96,
      15/32, 47/96, 49/96, 17/32, 53/96, 55/96, 19/32, 59/96, 61/96, 31/48, 21/32, 2/3] := by
  norm_num [Mesh]

theorem negFloor_holds {x : ℝ} (hx : x ∈ Icc (0:ℝ) (2/3)) :
    (1 + 5027/1000*x + 911/200*x^2)^3/15 ≤ 7/25 + 62*x^3 := by
  have hP : MonotoneOn (fun x : ℝ => 7/25 + 62*x^3) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show 7/25 + 62*u^3 ≤ 7/25 + 62*v^3
    gcongr
  have hN : MonotoneOn (fun x : ℝ => (1 + 5027/1000*x + 911/200*x^2)^3/15) (Ici 0) := by
    intro u hu v _ uv
    simp only [mem_Ici] at hu
    show (1 + 5027/1000*u + 911/200*u^2)^3/15 ≤ (1 + 5027/1000*v + 911/200*v^2)^3/15
    gcongr
  have h := Mesh.holds hP hN _ 0 le_rfl negFloor_mesh x
  simp only [Mesh.last] at h
  exact h hx

/-! ## The interval in light units -/

namespace Flat
variable {X T a R w : ℝ → ℝ} {K L b : ℝ}

/-- When `0 < L ≤ 1/10`, the fit at the first event pins the launch rate:
`5 - 211L/1000 ≤ R(0) < 5`, and then `K ≥ 75 - 733L/100`. -/
theorem rate_above (U : Flat X T a R w K L b) {s : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (l₀ : 0 < L) (l₁ : L ≤ 1/10) :
    R 0 < 5 ∧ 5 - 211/1000*L ≤ R 0 ∧ 75 - 733/100*L ≤ K := by
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hs.1.trans hs.2⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  have Xs' : ∀ y ∈ Icc 0 s, 0 ≤ X y ∧ X y ≤ 1/3 := fun y hy =>
    ⟨U.light_nonneg (sub hy), Xs ▸ U.light_mono.monotoneOn (sub hy) hs hy.2⟩
  -- The fit at the first event puts `R(0)` below `5`.
  have k₁ := U.compare hs (ε := 1) [0, 0, 0, 1/6] cube_zero.1 cube_zero.2.1 cube_zero.2.2
    (fun y hy => by
      rw [cube_one]
      have := one_le_pow₀ (n := 3) (a₁ y (sub hy))
      have : 0 ≤ L*(a y^3 - 1) := mul_nonneg l₀.le (by linarith)
      linarith)
  rw [Xs, Ts, cube_one_third, Kl] at k₁
  norm_num at k₁
  have H5 : R 0 < 5 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h H₀.le]
  -- A bootstrap roof on the first stretch.
  have P2 := U.upper hs (β := posBoot) (by norm_num [posBoot, poly])
    (by rw [posBoot_slope]; exact H5)
    (fun y hy le => by
      rw [posBoot_bend]
      obtain ⟨x₀, x₁⟩ := Xs' y hy
      have pm : poly posBoot (X y) ≤ 119/36 := by
        rw [posBoot_eq]
        nlinarith [mul_nonneg x₀ (by linarith : (0:ℝ) ≤ 1/3 - X y)]
      have a3 := pow_le_pow_left₀ (by linarith [a₁ y (sub hy)] : (0:ℝ) ≤ a y) (le.trans pm) 3
      norm_num at a3
      have La := mul_le_mul_of_nonneg_left a3 l₀.le
      have H2 : R 0^2 < 25 := by nlinarith
      rw [Kl]
      linarith)
  -- The fit then puts `R(0)` above `5 - 211L/1000`.
  have k₃ := U.compare hs (ε := -1) posBootCube posBootCube_zero.1 posBootCube_zero.2.1
    posBootCube_zero.2.2 (fun y hy => by
      rw [posBootCube_eq]
      have g := P2.2 y hy
      have a3 : a y^3 ≤ poly posBoot (X y)^3 :=
        pow_le_pow_left₀ (by linarith [a₁ y (sub hy)]) (by linarith) 3
      have := mul_le_mul_of_nonneg_left a3 l₀.le
      linarith)
  rw [Xs, Ts, posBootCube_third, Kl] at k₃
  norm_num at k₃
  have u₁ : 5 - R 0 ≤ 1 := by nlinarith [mul_pos (sub_pos.mpr H5) H₀]
  have Hlo : 5 - 211/1000*L ≤ R 0 := by
    nlinarith [mul_nonneg (sub_pos.mpr H5).le (by linarith : (0:ℝ) ≤ R 0 - 4)]
  have Klo : 75 - 733/100*L ≤ K := by
    rw [Kl]
    nlinarith [mul_le_mul Hlo Hlo (by linarith) H₀.le]
  exact ⟨H5, Hlo, Klo⟩

/-- When `-1/10 ≤ L < 0` and proper time at the second event is at most `8/3`,
the fit at the first event pins the launch rate: `5 < R(0) < 5.027`. -/
theorem rate_below (U : Flat X T a R w K L b) {s t : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (ht : t ∈ Icc 0 b) (Xt : X t = 2/3) (Tt : T t ≤ 8/3) (l₀ : L < 0)
    (l₁ : -1/10 ≤ L) : 5 < R 0 ∧ R 0 < 5027/1000 := by
  have s₀ : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    rw [U.X0] at Xs
    norm_num at Xs)
  have st : s < t := by
    by_contra! h
    have k := U.light_mono.monotoneOn ht hs h
    rw [Xs, Xt] at k
    norm_num at k
  have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hs.1.trans hs.2⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  -- The fit at the first event puts `R(0)` above `5`.
  have k₁ := U.compare hs (ε := -1) [0, 0, 0, 1/6] cube_zero.1 cube_zero.2.1 cube_zero.2.2
    (fun y hy => by
      rw [cube_one]
      have := one_le_pow₀ (n := 3) (a₁ y (sub hy))
      have : L*(a y^3 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg l₀.le (by linarith)
      linarith)
  rw [Xs, Ts, cube_one_third, Kl] at k₁
  norm_num at k₁
  have H5 : 5 < R 0 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h H₀.le]
  -- The second half cycle bounds the scale at the first event by `6`.
  have as6 : a s ≤ 6 := by
    have d : ∀ y ∈ Icc s t, HasDerivAt (fun y => T y - a s*X y) (w y*(a y - a s)) y :=
      fun y hy => ((U.dT y ⟨s₀.le.trans hy.1, hy.2.trans ht.2⟩).sub
        ((U.dX y ⟨s₀.le.trans hy.1, hy.2.trans ht.2⟩).const_mul (a s))).congr_deriv (by ring)
    have m := rises d (fun y hy => mul_nonneg
      (U.rate y ⟨s₀.le.trans hy.1.le, hy.2.le.trans ht.2⟩).le
      (sub_nonneg.mpr (U.scale_mono hs ⟨s₀.le.trans hy.1.le, hy.2.le.trans ht.2⟩ hy.1.le)))
    have k := m ⟨le_rfl, st.le⟩ ⟨st.le, le_rfl⟩ st.le
    simp only [Xs, Ts, Xt] at k
    linarith
  -- The fit then puts `R(0)` below `6.11`.
  have k₂ := U.compare hs (ε := 1) [0, 0, 0, 36] cube_216_zero.1 cube_216_zero.2.1
    cube_216_zero.2.2 (fun y hy => by
      rw [cube_216]
      have a6 : a y ≤ 6 := (U.scale_mono (sub hy) hs hy.2).trans as6
      have a3 := pow_le_pow_left₀ (by linarith [a₁ y (sub hy)] : (0:ℝ) ≤ a y) a6 3
      norm_num at a3
      have : 0 ≤ L*(a y^3 - 216) := mul_nonneg_of_nonpos_of_nonpos l₀.le (by linarith)
      linarith)
  rw [Xs, Ts, cube_216_third, Kl] at k₂
  norm_num at k₂
  have H611 : R 0 < 611/100 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h H₀.le]
  -- A bootstrap roof on the first stretch, then `R(0) < 5.027`.
  have N3 := U.upper hs (β := negBoot) (by norm_num [negBoot, poly])
    (by rw [negBoot_slope]; exact H611)
    (fun y hy _ => by
      rw [negBoot_bend]
      have : L*a y^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg l₀.le
        (pow_nonneg (by linarith [a₁ y (sub hy)]) 3)
      have H2 : R 0^2 < 373321/10000 := by nlinarith
      rw [Kl]
      linarith)
  have k₃ := U.compare hs (ε := 1) negBootCube negBootCube_zero.1 negBootCube_zero.2.1
    negBootCube_zero.2.2 (fun y hy => by
      rw [negBootCube_eq]
      have g := N3.2 y hy
      have a3 : a y^3 ≤ poly negBoot (X y)^3 :=
        pow_le_pow_left₀ (by linarith [a₁ y (sub hy)]) (by linarith) 3
      have := mul_le_mul_of_nonpos_left a3 l₀.le
      linarith)
  rw [Xs, Ts, negBootCube_third, Kl] at k₃
  norm_num at k₃
  have H5027 : R 0 < 5027/1000 := by nlinarith [sq_nonneg (R 0 - 5)]
  exact ⟨H5, H5027⟩

/-- When `0 < L ≤ 1/10`, the readings of the example put `T(b) - 20/9` strictly
between `19L/50` and `41L/100`. -/
theorem above (U : Flat X T a R w K L b) {s : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (Xb : X b = 2/3) (l₀ : 0 < L) (l₁ : L ≤ 1/10) :
    19/50*L < T b - 20/9 ∧ T b - 20/9 < 41/100*L := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  have Xb' : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 (2/3) := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  obtain ⟨H5, Hlo, Klo⟩ := U.rate_above hs Xs Ts l₀ l₁
  -- The floor.
  have P4 := U.lower hb (β := posFloor) (by norm_num [posFloor, poly])
    (by rw [posFloor_slope]; linarith)
    (fun y hy => by
      rw [posFloor_bend]
      have := mul_nonneg l₀.le (pow_nonneg (by linarith [a₁ y hy] : (0:ℝ) ≤ a y) 3)
      linarith)
  have lo := U.track hs Xs Ts Xb (ε := 1) (c₂ := -97029/500000) (c₃ := -1023261/1250000)
    (β := posFloor) (ψ := posFloorGap) (by norm_num [posFloor, poly])
    posFloorGap_zero.1 posFloorGap_zero.2.1 posFloorGap_zero.2.2 posFloorGap_bend
    (U.cubes_lower (by linarith) posFloor_mono (by norm_num [posFloor, poly]) Xb' P4.1 P4.2)
    (fun p => by
      rw [Kl]
      nlinarith [sq_nonneg (R 0 - 5)])
    (by
      have := mul_neg_of_pos_of_neg l₀ posFloorGap_third
      linarith)
  -- The roof, by a first exit.
  have P5 := U.upper hb (β := posRoof) (by norm_num [posRoof, poly])
    (by rw [posRoof_slope]; exact H5)
    (fun y hy le => by
      rw [posRoof_bend]
      obtain ⟨x₀, x₁⟩ := Xb' y hy
      have m := posRoof_holds ⟨x₀, x₁⟩
      rw [← posRoof_eq] at m
      have a0 : 0 ≤ a y := by linarith [a₁ y hy]
      have p1 : 1 ≤ poly posRoof (X y) := by linarith [a₁ y hy]
      have a3 : a y^3 ≤ poly posRoof (X y)^3 := pow_le_pow_left₀ a0 le 3
      have p3 : 1 ≤ poly posRoof (X y)^3 := one_le_pow₀ p1
      have H2 : R 0^2 < 25 := by nlinarith
      rw [Kl]
      nlinarith [mul_le_mul_of_nonneg_left a3 l₀.le,
        mul_le_mul_of_nonneg_right l₁ (by linarith : (0:ℝ) ≤ 2/3*poly posRoof (X y)^3 - 3/25)])
  have hi := U.track hs Xs Ts Xb (ε := -1) (c₂ := -49199/250000) (c₃ := -827071/1000000)
    (β := posRoof) (ψ := posRoofGap) (by norm_num [posRoof, poly])
    posRoofGap_zero.1 posRoofGap_zero.2.1 posRoofGap_zero.2.2 posRoofGap_bend
    (U.cubes_upper (by linarith) P5.1 P5.2)
    (fun p => by
      have hl : R 0 < 5 + L*(-49199/250000) := by linarith
      have h2 := pow_lt_pow_left₀ hl H₀.le (by norm_num : (2:ℕ) ≠ 0)
      have LL := mul_le_mul_of_nonneg_left l₁ l₀.le
      rw [Kl]
      nlinarith)
    (by
      have := mul_pos l₀ posRoofGap_third
      linarith)
  constructor
  · have := mul_lt_mul_of_pos_left posFloorGap_two l₀
    linarith
  · have := mul_lt_mul_of_pos_left posRoofGap_two l₀
    linarith

/-- When `-1/10 ≤ L < 0` and proper time at the second event is at most `8/3`,
the readings of the example put `T(b) - 20/9` strictly between `2L/5` and
`9L/25`. -/
theorem below (U : Flat X T a R w K L b) {s : ℝ} (hs : s ∈ Icc 0 b) (Xs : X s = 1/3)
    (Ts : T s = 2/3) (Xb : X b = 2/3) (Tb : T b ≤ 8/3) (l₀ : L < 0) (l₁ : -1/10 ≤ L) :
    2/5*L < T b - 20/9 ∧ T b - 20/9 < 9/25*L := by
  have hb : b ∈ Icc 0 b := ⟨hs.1.trans hs.2, le_rfl⟩
  have H₀ : 0 < R 0 := U.rise 0 ⟨le_rfl, hb.1⟩
  have Kl : K = 3*R 0^2 - L := by linarith [U.launch]
  have a₁ : ∀ y ∈ Icc 0 b, 1 ≤ a y := fun y hy => U.one_le hy
  have Xb' : ∀ y ∈ Icc 0 b, X y ∈ Icc 0 (2/3) := fun y hy =>
    ⟨U.light_nonneg hy, Xb ▸ U.light_mono.monotoneOn hy hb hy.2⟩
  obtain ⟨H5, H5027⟩ := U.rate_below hs Xs Ts hb Xb Tb l₀ l₁
  -- The roof.
  have N5 := U.upper hb (β := negRoof) (by norm_num [negRoof, poly])
    (by rw [negRoof_slope]; exact H5027)
    (fun y hy _ => by
      rw [negRoof_bend]
      have : L*a y^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg l₀.le
        (pow_nonneg (by linarith [a₁ y hy]) 3)
      have H2 : R 0^2 < 25270729/1000000 := by nlinarith
      rw [Kl]
      linarith)
  have up := U.track hs Xs Ts Xb (ε := 1) (c₂ := -197297/1000000) (c₃ := -2075673/2500000)
    (β := negRoof) (ψ := negRoofGap) (by norm_num [negRoof, poly])
    negRoofGap_zero.1 negRoofGap_zero.2.1 negRoofGap_zero.2.2 negRoofGap_bend
    (U.cubes_upper (by linarith) N5.1 N5.2)
    (fun p => by
      rw [Kl]
      nlinarith [sq_nonneg (R 0 - 5)])
    (by
      have := mul_neg_of_neg_of_pos l₀ negRoofGap_third
      linarith)
  -- The floor.
  have N6 := U.lower hb (β := negFloor) (by norm_num [negFloor, poly])
    (by rw [negFloor_slope]; linarith)
    (fun y hy => by
      rw [negFloor_bend]
      obtain ⟨x₀, x₁⟩ := Xb' y hy
      have m := negFloor_holds ⟨x₀, x₁⟩
      rw [← negRoof_eq] at m
      have g := N5.2 y hy
      have a0 : 0 ≤ a y := by linarith [a₁ y hy]
      have a3 : a y^3 ≤ poly negRoof (X y)^3 := pow_le_pow_left₀ a0 (by linarith) 3
      have p3 : 0 ≤ poly negRoof (X y)^3 := (pow_nonneg a0 3).trans a3
      have H2 : 25 < R 0^2 := by nlinarith
      rw [Kl]
      nlinarith [mul_le_mul_of_nonpos_left a3 l₀.le, mul_le_mul_of_nonneg_right l₁ p3])
  have lo := U.track hs Xs Ts Xb (ε := -1) (c₂ := -194407/1000000) (c₃ := -410613/500000)
    (β := negFloor) (ψ := negFloorGap) (by norm_num [negFloor, poly])
    negFloorGap_zero.1 negFloorGap_zero.2.1 negFloorGap_zero.2.2 negFloorGap_bend
    (U.cubes_lower (by linarith) negFloor_mono (by norm_num [negFloor, poly]) Xb' N6.1 N6.2)
    (fun p => by
      have hl : R 0 < 5 + L*(-194407/1000000) := by linarith
      have h2 := pow_lt_pow_left₀ hl H₀.le (by norm_num : (2:ℕ) ≠ 0)
      have LL := mul_le_mul_of_nonpos_left l₁ l₀.le
      rw [Kl]
      nlinarith)
    (by
      have := mul_pos_of_neg_of_neg l₀ negFloorGap_third
      linarith)
  constructor
  · have := mul_lt_mul_of_neg_left negRoofGap_two l₀
    linarith
  · have := mul_lt_mul_of_neg_left negFloorGap_two l₀
    linarith

end Flat

/-! ## The example -/

/-- Under any natural response, a coupled history of the example is, in light
units, a flat history: `X = η/π`, `T = τ/π`, `R = π a²H`, `w = N/(aπ)`,
`K = κπ²` and `L = Λπ²`. -/
theorem probe_light_units {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g) (u : t ∈ C.D) :
    Flat (fun y => C.η y/π) (fun y => C.τ y/π) C.a (fun y => π*(C.a y^2*C.H y))
      (fun y => C.N y/(C.a y*π)) (κ*π^2) (Λ*π^2) t := by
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
  · show 3*(π*(C.a 0^2*C.H 0))^2 = κ*π^2 + Λ*π^2
    have l := (r.launch_law e).1
    rw [A, probe_source.2] at l
    rw [C.size0]
    linear_combination π^2*l

/-- Under any natural response with `|Λ|π² ≤ 1/10`, the readings of
`probe_vacuum` bound the vacuum term by proper time at the second event.
With `D = τ_t/π - 20/9`, `D` lies strictly between `19Λπ²/50` and `41Λπ²/100`
when `Λ > 0`, and strictly between `2Λπ²/5` and `9Λπ²/25` when `Λ < 0`. -/
theorem probe_interval {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (small : |Λ| * π^2 ≤ 1/10) :
    (0 < Λ → 19/50*(Λ*π^2) < C.τ t/π - 20/9 ∧ C.τ t/π - 20/9 < 41/100*(Λ*π^2)) ∧
    (Λ < 0 → 2/5*(Λ*π^2) < C.τ t/π - 20/9 ∧ C.τ t/π - 20/9 < 9/25*(Λ*π^2)) := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  have ηs : C.η s = π/3 := by
    have q := probe.reads (x := C.η s) (by rw [ν₁,one_mul]; exact l₀.le)
      (by rw [ν₁,one_mul]; exact l₁)
    rw [← (r.toMotion.probabilities us).2,L,probe_times.1] at q
    exact q.symm
  have τs : C.τ s = 2*π/3 := by
    have q := probe.clocks (x := C.τ s) (by rw [m₃]; positivity) (by rw [m₃]; linarith)
    rw [← (r.toMotion.probabilities us).1,M,probe_times.2.1] at q
    exact q.symm
  have ηt : C.η t = 2*π/3 := by
    have q := probe.reads (x := C.η t) (by rw [ν₁,one_mul]; exact b₀)
      (by rw [ν₁,one_mul]; exact b₁)
    rw [← (r.toMotion.probabilities u).2,N,probe_times.2.2] at q
    exact q.symm
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have U := probe_light_units e r u
  have hs : s ∈ Icc 0 t := ⟨s₀.le, st.le⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xb : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tb : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have π₂ : 0 < π^2 := by positivity
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [abs_of_pos p] at small
    exact U.above hs Xs Ts Xb (mul_pos p π₂) small
  · rw [abs_of_neg p] at small
    exact U.below hs Xs Ts Xb Tb (mul_neg_of_neg_of_pos p π₂) (by linarith)

/-- The same readings give an interval for `Λ`: unless `Λ = 0`, the gap
`D = τ_t/π - 20/9` is nonzero and `Λπ²/D` lies strictly between `100/41` and
`25/9`. -/
theorem probe_ratio {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (small : |Λ| * π^2 ≤ 1/10) (Λ₀ : Λ ≠ 0) :
    C.τ t/π - 20/9 ≠ 0 ∧ 100/41 < Λ*π^2/(C.τ t/π - 20/9) ∧
      Λ*π^2/(C.τ t/π - 20/9) < 25/9 := by
  obtain ⟨pos, neg⟩ := probe_interval e r us l₀ l₁ m₁ u b₀ b₁ n₁ L M N small
  have π₂ : 0 < π^2 := by positivity
  rcases Λ₀.lt_or_gt with p | p
  · obtain ⟨h₁, h₂⟩ := neg p
    have q := mul_neg_of_neg_of_pos p π₂
    have D₀ : C.τ t/π - 20/9 < 0 := by linarith
    refine ⟨D₀.ne, ?_, ?_⟩
    · rw [lt_div_iff_of_neg D₀]
      linarith
    · rw [div_lt_iff_of_neg D₀]
      linarith
  · obtain ⟨h₁, h₂⟩ := pos p
    have q := mul_pos p π₂
    have D₀ : 0 < C.τ t/π - 20/9 := by linarith
    refine ⟨D₀.ne', ?_, ?_⟩
    · rw [lt_div_iff₀ D₀]
      linarith
    · rw [div_lt_iff₀ D₀]
      linarith

end
end Theory.EventGeometry.Feedback
