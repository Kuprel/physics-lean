import math.AdSSeriesAlgebra

/-!
# The calculus of sums of convergent double series, as one hypothesis

`DoubleSeries` defines the sum `eval U` of a formal series `U = ∑ uₘₙ tᵐ yⁿ` and convergence
`Converges U τ r` on the open box `|t| < τ`, `|y| < r`. The modules that turn the formal solution
of the regular Einstein–scalar system into functions only use a short list of facts about these
sums. This file collects that list in one structure, `EvalCalculus τ r`, and derives the
consequences that the assembly needs.

`EvalCalculus τ r` is a hypothesis here. It is not proved in this file. Its fields are the usual
lemmas of a library of convergent double power series on the box:

* constants and `y` converge, and convergence is closed under sums, products and the two formal
  derivatives;
* on the box the sum of a constant is the constant, the sum of `y` is `y`, and the sum is additive
  and multiplicative on convergent series;
* the sum of a convergent series has the partial derivatives given by the formal derivatives, and
  it is smooth on the box;
* on the axis `y = 0` and on the slice `t = 0` the sum is the sum of the single series of the
  terms without `y`, respectively without `t`;
* a geometric bound on the coefficients gives the geometric bound on the sum.

Derived here from these fields: negation, subtraction, powers, the numerals `1`, `2`, `4`, `8`,
and the values on the axis and on the initial slice of a series whose terms there are those of a
constant. The structure `Ev τ r t y U u` records that `U` converges on the box and has the sum `u`
at the point `(t, y)`. It lets one evaluate a polynomial expression in convergent series in one
term. Nothing in this file says that any particular series converges.
-/
namespace Theory.AdSAnalytic
noncomputable section
set_option autoImplicit false
open Set (Ioo)
open Theory.DoubleSeries

/-- The facts about sums of convergent double series on the box `|t| < τ`, `|y| < r` that the
assembly of the analytic solution uses. Each field is a standard property of convergent power
series in two variables. The structure is a hypothesis of this lane: it is to be proved from a
library of such series. -/
structure EvalCalculus (τ r : ℝ) : Prop where
  /-- A constant converges. -/
  conv_const : ∀ c : ℝ, Converges (const c) τ r
  /-- The series `y` converges. -/
  conv_Y : Converges Y τ r
  /-- A sum of convergent series converges. -/
  conv_add : ∀ U V : Formal, Converges U τ r → Converges V τ r → Converges (U + V) τ r
  /-- A product of convergent series converges. -/
  conv_mul : ∀ U V : Formal, Converges U τ r → Converges V τ r → Converges (U * V) τ r
  /-- The formal derivative in `t` of a convergent series converges. -/
  conv_dt : ∀ U : Formal, Converges U τ r → Converges (dt U) τ r
  /-- The formal derivative in `y` of a convergent series converges. -/
  conv_dy : ∀ U : Formal, Converges U τ r → Converges (dy U) τ r
  /-- The sum of a constant. -/
  eval_const : ∀ c t y : ℝ, t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r → eval (const c) (t, y) = c
  /-- The sum of the series `y`. -/
  eval_Y : ∀ t y : ℝ, t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r → eval Y (t, y) = y
  /-- The sum is additive. -/
  eval_add : ∀ U V : Formal, Converges U τ r → Converges V τ r → ∀ t y : ℝ,
    t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r → eval (U + V) (t, y) = eval U (t, y) + eval V (t, y)
  /-- The sum is multiplicative. -/
  eval_mul : ∀ U V : Formal, Converges U τ r → Converges V τ r → ∀ t y : ℝ,
    t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r → eval (U * V) (t, y) = eval U (t, y) * eval V (t, y)
  /-- The derivative in `t` of the sum is the sum of the formal derivative. -/
  hasDerivAt_dt : ∀ U : Formal, Converges U τ r → ∀ t y : ℝ, t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r →
    HasDerivAt (fun s => eval U (s, y)) (eval (dt U) (t, y)) t
  /-- The derivative in `y` of the sum is the sum of the formal derivative. -/
  hasDerivAt_dy : ∀ U : Formal, Converges U τ r → ∀ t y : ℝ, t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r →
    HasDerivAt (fun v => eval U (t, v)) (eval (dy U) (t, y)) y
  /-- The sum of a convergent series is smooth on the box. -/
  contDiffOn : ∀ U : Formal, Converges U τ r →
    ContDiffOn ℝ (⊤ : ℕ∞) (eval U) (Ioo (-τ) τ ×ˢ Ioo (-r) r)
  /-- On the axis `y = 0` only the terms without `y` contribute. -/
  eval_axis : ∀ U : Formal, Converges U τ r → ∀ t : ℝ, t ∈ Ioo (-τ) τ → (0 : ℝ) ∈ Ioo (-r) r →
    eval U (t, 0) = ∑' m : ℕ, coeff₂ U m 0 * t ^ m
  /-- On the slice `t = 0` only the terms without `t` contribute. -/
  eval_initial : ∀ U : Formal, Converges U τ r → ∀ y : ℝ, (0 : ℝ) ∈ Ioo (-τ) τ →
    y ∈ Ioo (-r) r → eval U (0, y) = ∑' n : ℕ, coeff₂ U 0 n * y ^ n
  /-- A geometric bound on the coefficients bounds the sum by the product of two geometric
  series. -/
  abs_eval_le : ∀ U : Formal, Converges U τ r → ∀ C a b t y : ℝ, 0 ≤ a → 0 ≤ b →
    (∀ m n : ℕ, |coeff₂ U m n| ≤ C * a ^ m * b ^ n) → t ∈ Ioo (-τ) τ → y ∈ Ioo (-r) r →
    a * |t| < 1 → b * |y| < 1 → |eval U (t, y)| ≤ C / ((1 - a * |t|) * (1 - b * |y|))

/-- The negative of a series is its product with the constant `-1`. -/
theorem neg_eq_const_mul (U : Formal) : -U = const (-1) * U := by
  rw [AdSSeries.const_neg, AdSSeries.const_one, neg_one_mul]

/-- The single series `c + 0·t + 0·t² + ⋯` has the sum `c`. -/
theorem tsum_ite_mul (c t : ℝ) : ∑' m : ℕ, (if m = 0 then c else 0) * t ^ m = c := by
  have h : ∀ m : ℕ, m ≠ 0 → (if m = 0 then c else 0) * t ^ m = 0 := fun m hm => by
    rw [ite_eq_right hm, zero_mul]
  rw [tsum_eq_single 0 h, ite_eq_left rfl, pow_zero, mul_one]

namespace EvalCalculus
variable {τ r t y : ℝ} {U V : Formal}

theorem conv_neg (cal : EvalCalculus τ r) (hU : Converges U τ r) : Converges (-U) τ r := by
  rw [neg_eq_const_mul U]
  exact cal.conv_mul _ _ (cal.conv_const _) hU

theorem eval_neg (cal : EvalCalculus τ r) (hU : Converges U τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : eval (-U) (t, y) = -eval U (t, y) := by
  rw [neg_eq_const_mul U, cal.eval_mul _ _ (cal.conv_const _) hU t y ht hy,
    cal.eval_const _ t y ht hy, neg_one_mul]

theorem conv_sub (cal : EvalCalculus τ r) (hU : Converges U τ r) (hV : Converges V τ r) :
    Converges (U - V) τ r := by
  rw [sub_eq_add_neg U V]
  exact cal.conv_add _ _ hU (cal.conv_neg hV)

theorem eval_sub (cal : EvalCalculus τ r) (hU : Converges U τ r) (hV : Converges V τ r)
    (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ioo (-r) r) :
    eval (U - V) (t, y) = eval U (t, y) - eval V (t, y) := by
  rw [sub_eq_add_neg U V, cal.eval_add _ _ hU (cal.conv_neg hV) t y ht hy,
    cal.eval_neg hV ht hy, ← sub_eq_add_neg]

theorem conv_one (cal : EvalCalculus τ r) : Converges (1 : Formal) τ r := by
  have h := cal.conv_const 1
  rwa [AdSSeries.const_one] at h

theorem eval_one (cal : EvalCalculus τ r) (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ioo (-r) r) :
    eval (1 : Formal) (t, y) = 1 := by
  have h := cal.eval_const 1 t y ht hy
  rwa [AdSSeries.const_one] at h

/-- The numerals of the ring of formal series converge. -/
theorem conv_ofNat (cal : EvalCalculus τ r) (n : ℕ) [n.AtLeastTwo] :
    Converges (OfNat.ofNat n : Formal) τ r := by
  have h := cal.conv_const (OfNat.ofNat n)
  rwa [AdSSeries.const_ofNat] at h

/-- The sum of a numeral is that numeral. -/
theorem eval_ofNat (cal : EvalCalculus τ r) (n : ℕ) [n.AtLeastTwo] (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : eval (OfNat.ofNat n : Formal) (t, y) = (OfNat.ofNat n : ℝ) := by
  have h := cal.eval_const (OfNat.ofNat n) t y ht hy
  rwa [AdSSeries.const_ofNat] at h

theorem conv_two (cal : EvalCalculus τ r) : Converges (2 : Formal) τ r := cal.conv_ofNat 2

theorem conv_four (cal : EvalCalculus τ r) : Converges (4 : Formal) τ r := cal.conv_ofNat 4

theorem conv_eight (cal : EvalCalculus τ r) : Converges (8 : Formal) τ r := cal.conv_ofNat 8

theorem conv_pow (cal : EvalCalculus τ r) (hU : Converges U τ r) (k : ℕ) :
    Converges (U ^ k) τ r := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact cal.conv_one
  | succ k ih =>
    rw [pow_succ U k]
    exact cal.conv_mul _ _ ih hU

theorem eval_pow (cal : EvalCalculus τ r) (hU : Converges U τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) (k : ℕ) : eval (U ^ k) (t, y) = eval U (t, y) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact cal.eval_one ht hy
  | succ k ih =>
    rw [pow_succ U k, cal.eval_mul _ _ (cal.conv_pow hU k) hU t y ht hy, ih,
      pow_succ (eval U (t, y)) k]

/-- On the axis `y = 0`, a convergent series whose terms without `y` are those of the constant
`c` has the sum `c`. -/
theorem eval_axis_of (cal : EvalCalculus τ r) (hU : Converges U τ r) {c : ℝ}
    (hc : ∀ m : ℕ, coeff₂ U m 0 = if m = 0 then c else 0) (ht : t ∈ Ioo (-τ) τ)
    (h0 : (0 : ℝ) ∈ Ioo (-r) r) : eval U (t, 0) = c := by
  have hc' : ∀ m : ℕ, coeff₂ U m 0 * t ^ m = (if m = 0 then c else 0) * t ^ m := fun m => by
    rw [hc m]
  rw [cal.eval_axis U hU t ht h0, tsum_congr hc']
  exact tsum_ite_mul c t

/-- On the slice `t = 0`, a convergent series whose terms without `t` are those of the constant
`c` has the sum `c`. -/
theorem eval_initial_of (cal : EvalCalculus τ r) (hU : Converges U τ r) {c : ℝ}
    (hc : ∀ n : ℕ, coeff₂ U 0 n = if n = 0 then c else 0) (h0 : (0 : ℝ) ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : eval U (0, y) = c := by
  have hc' : ∀ n : ℕ, coeff₂ U 0 n * y ^ n = (if n = 0 then c else 0) * y ^ n := fun n => by
    rw [hc n]
  rw [cal.eval_initial U hU y h0 hy, tsum_congr hc']
  exact tsum_ite_mul c y

end EvalCalculus

/-- A point `(t, y)` of the box `|t| < τ`, `|y| < r`, together with the calculus on the box. -/
structure At (τ r t y : ℝ) : Prop where
  cal : EvalCalculus τ r
  ht : t ∈ Ioo (-τ) τ
  hy : y ∈ Ioo (-r) r

/-- The series `U` converges on the box `|t| < τ`, `|y| < r`, and its sum at `(t, y)` is `u`. -/
structure Ev (τ r t y : ℝ) (U : Formal) (u : ℝ) : Prop where
  conv : Converges U τ r
  val : eval U (t, y) = u

variable {τ r t y : ℝ} {U V : Formal} {u v : ℝ}

/-- Equal series have equal sums. -/
theorem Ev.congr (hU : Ev τ r t y U u) (hV : Ev τ r t y V v) (h : U = V) : u = v :=
  hU.val.symm.trans ((congrArg (fun W => eval W (t, y)) h).trans hV.val)

namespace At

/-- A convergent series has its sum. -/
theorem of (_p : At τ r t y) (hU : Converges U τ r) : Ev τ r t y U (eval U (t, y)) :=
  ⟨hU, rfl⟩

theorem cst (p : At τ r t y) (c : ℝ) : Ev τ r t y (const c) c :=
  ⟨p.cal.conv_const c, p.cal.eval_const c t y p.ht p.hy⟩

theorem var (p : At τ r t y) : Ev τ r t y Y y :=
  ⟨p.cal.conv_Y, p.cal.eval_Y t y p.ht p.hy⟩

theorem one (p : At τ r t y) : Ev τ r t y 1 1 :=
  ⟨p.cal.conv_one, p.cal.eval_one p.ht p.hy⟩

theorem two (p : At τ r t y) : Ev τ r t y 2 2 :=
  ⟨p.cal.conv_two, p.cal.eval_ofNat 2 p.ht p.hy⟩

theorem four (p : At τ r t y) : Ev τ r t y 4 4 :=
  ⟨p.cal.conv_four, p.cal.eval_ofNat 4 p.ht p.hy⟩

theorem eight (p : At τ r t y) : Ev τ r t y 8 8 :=
  ⟨p.cal.conv_eight, p.cal.eval_ofNat 8 p.ht p.hy⟩

theorem add (p : At τ r t y) (hU : Ev τ r t y U u) (hV : Ev τ r t y V v) :
    Ev τ r t y (U + V) (u + v) :=
  ⟨p.cal.conv_add U V hU.conv hV.conv,
    (p.cal.eval_add U V hU.conv hV.conv t y p.ht p.hy).trans (by rw [hU.val, hV.val])⟩

theorem sub (p : At τ r t y) (hU : Ev τ r t y U u) (hV : Ev τ r t y V v) :
    Ev τ r t y (U - V) (u - v) :=
  ⟨p.cal.conv_sub hU.conv hV.conv,
    (p.cal.eval_sub hU.conv hV.conv p.ht p.hy).trans (by rw [hU.val, hV.val])⟩

theorem mul (p : At τ r t y) (hU : Ev τ r t y U u) (hV : Ev τ r t y V v) :
    Ev τ r t y (U * V) (u * v) :=
  ⟨p.cal.conv_mul U V hU.conv hV.conv,
    (p.cal.eval_mul U V hU.conv hV.conv t y p.ht p.hy).trans (by rw [hU.val, hV.val])⟩

theorem pow (p : At τ r t y) (hU : Ev τ r t y U u) (k : ℕ) : Ev τ r t y (U ^ k) (u ^ k) :=
  ⟨p.cal.conv_pow hU.conv k, (p.cal.eval_pow hU.conv p.ht p.hy k).trans (by rw [hU.val])⟩

end At

end
end Theory.AdSAnalytic
