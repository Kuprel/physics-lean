import Mathlib

/-!
# Dot products of packed integer rows

Read a base-2^112 digit of the product of two integers, one with its digits
reversed. The bounds below exclude carries from all lower powers and overflow
of the desired digit. This lets the kernel check a Gram matrix using its
built-in natural-number multiplication.
-/

set_option autoImplicit false

namespace Theory.KitaevPacking
open Finset

section
variable {b s n : ℕ}

private theorem unpack (x b n : ℕ) :
    x % b^n = ∑ i ∈ range n, b^i * (x / b^i % b) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, sum_range_succ]

private theorem carry (y : ℕ) (hb : 0 < b)
    (hy : ∀ i < n, y / b^i % b < s) (k : ℕ) (hk : k ≤ n) :
    y % b^k * b ≤ b^k * s := by
  cases k with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Nat.mod_pow_succ, pow_succ, mul_right_comm (b^k) b]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ b^k + b^k * (y / b^k % b) := Nat.add_le_add_right
        (Nat.mod_lt y (by positivity)).le _
      _ = b^k * (y / b^k % b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hy k (by omega))

private theorem middle (x y : ℕ) (hb : 0 < b)
    (hd : (n+1)*s*s < b)
    (hx : ∀ i < n+1, x / b^i % b < s)
    (hy : ∀ i < n+1, y / b^i % b < s) :
    x*y / b^n % b = ∑ i ∈ range (n+1), (x / b^i % b) * (y / b^(n-i) % b) := by
  let lo (i : ℕ) := b^i * (x / b^i % b) * (y % b^(n-i))
  let mi (i : ℕ) := (x / b^i % b) * (y / b^(n-i) % b)
  let hi (i : ℕ) := (x / b^i % b) * (y / b^(n-i) / b)
  let r := range (n+1)
  have part (i : ℕ) (h : i ∈ r) :
      b^i * (x / b^i % b) * y = lo i + b^n * (mi i + b * hi i) := by
    have he : b^n = b^i * b^(n-i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp h))]
    dsimp [lo, mi, hi]
    rw [he, ← mul_assoc b (x / b^i % b), mul_comm b (x / b^i % b),
      mul_assoc (x / b^i % b) b, ← mul_add, Nat.mod_add_div]
    rw [show b^i * b^(n-i) * (x / b^i % b * (y / b^(n-i))) =
        b^i * (x / b^i % b) * (b^(n-i) * (y / b^(n-i))) by ring,
        ← mul_add, Nat.mod_add_div]
  have hlo : ∑ i ∈ r, lo i < b^n := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le b)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ r, b^n * s * s := by
        apply sum_le_sum
        intro i h
        have h' := mem_range.mp h
        have he : b^i * b^(n-i) = b^n := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ h')]
        calc
          _ = b^i * (y % b^(n-i) * b) * (x / b^i % b) := by unfold lo; ring
          _ ≤ b^i * (b^(n-i) * s) * s :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (carry y hb hy (n-i) (by omega))) (hx i h').le
          _ = _ := by rw [← mul_assoc, he]
      _ = b^n * ((n+1)*s*s) := by simp only [r, sum_const, card_range, smul_eq_mul]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hd (by positivity)
  have hmi : ∑ i ∈ r, mi i < b := by
    refine lt_of_le_of_lt ?_ hd
    have h := sum_le_card_nsmul r mi (s*s) fun i hi' =>
      Nat.mul_le_mul (hx i (mem_range.mp hi')).le (hy (n-i) (by omega)).le
    simpa only [r, card_range, smul_eq_mul, mul_assoc] using h
  have decomp : x*y = (∑ i ∈ r, lo i) +
      b^n * ((∑ i ∈ r, mi i) + b * ((∑ i ∈ r, hi i) + x / b^(n+1)*y)) := by
    have h : (x % b^(n+1))*y = (∑ i ∈ r, lo i) +
        b^n * ((∑ i ∈ r, mi i) + b * ∑ i ∈ r, hi i) := by
      rw [unpack, sum_mul]
      have hu := sum_congr (s₁ := r) rfl part
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at hu
      exact hu
    calc
      x*y = x % b^(n+1)*y + b^(n+1) * (x / b^(n+1)) * y := by
        rw [← add_mul, Nat.mod_add_div]
      _ = _ := by rw [h, pow_succ]; ring
  rw [decomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmi]

private theorem total (x : ℕ) (hb : 1 < b) (hd : n*s < b-1)
    (hx : ∀ i < n, x / b^i % b < s) :
    x % b^n % (b-1) = ∑ i ∈ range n, x / b^i % b := by
  have h₁ : b ≡ 1 [MOD b-1] := by
    symm
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
  have h₂ : (∑ i ∈ range n, b^i * (x / b^i % b)) ≡
      (∑ i ∈ range n, x / b^i % b) [MOD b-1] := by
    refine Nat.ModEq.sum fun i _ => ?_
    simpa only [one_pow, one_mul] using (h₁.pow i).mul (Nat.ModEq.refl (x / b^i % b))
  have h₃ : ∑ i ∈ range n, x / b^i % b < b-1 := by
    apply lt_of_le_of_lt _ hd
    simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul
      (range n) (fun i => x / b^i % b) s fun i h => (hx i (mem_range.mp h)).le
  rw [unpack, show _ = _ from (h₂ : _ % _ = _ % _), Nat.mod_eq_of_lt h₃]

end

/-- Each signed entry is shifted by 2^51 before being stored. -/
def bias : ℕ := 2251799813685248
def radix : ℕ := 5192296858534827628530496329220096
def digit (x i : ℕ) : ℕ := (x >>> (112*i)) % radix
def value (x i : ℕ) : ℤ := (digit x i : ℤ) - (bias : ℤ)

/-- A row and its reversal. Data in both directions are checked before use. -/
structure Rows where
  fwd : ℕ → ℕ
  rev : ℕ → ℕ

def Rows.entry (A : Rows) (i j : ℕ) : ℤ := value (A.fwd i) j

def valid (d x y : ℕ) : Prop :=
  ∀ j < d, digit x j < 2*bias ∧ digit x j = digit y (d-1-j)

def Rows.Valid (A : Rows) (d : ℕ) : Prop :=
  ∀ i < d, valid d (A.fwd i) (A.rev i)

def checksum (d x : ℕ) : ℕ := x % radix^d % (radix-1)

def dot (d x y : ℕ) : ℤ :=
  (digit (x*y) (d-1) : ℤ) - (bias : ℤ) * (checksum d x + (checksum d y : ℤ)) +
    (d : ℤ) * (bias : ℤ) * (bias : ℤ)

theorem digit_eq (x k : ℕ) : digit x k = x / radix^k % radix := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, show 2^112 = radix by decide]

theorem checksum_eq {d x : ℕ} (hd : d ≤ 128) (hx : ∀ j < d, digit x j < 2*bias) :
    checksum d x = ∑ j ∈ range d, digit x j := by
  simp only [digit_eq] at hx ⊢
  exact total x (by decide)
    (lt_of_le_of_lt (Nat.mul_le_mul_right (2*bias) hd) (by decide)) hx

theorem dot_eq {d x y : ℕ} (hd : 0 < d) (hu : d ≤ 128)
    (hx : ∀ j < d, digit x j < 2*bias) (hy : ∀ j < d, digit y j < 2*bias) :
    dot d x y = ∑ j ∈ range d, value x j * value y (d-1-j) := by
  have hp : digit (x*y) (d-1) = ∑ j ∈ range d, digit x j * digit y (d-1-j) := by
    simp only [digit_eq] at hx hy ⊢
    cases d with
    | zero => omega
    | succ n =>
      exact middle x y (by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) (by decide)) hx hy
  rw [dot, hp, checksum_eq hu hx, checksum_eq hu hy, ← sum_range_reflect (digit y) d]
  have h : (d : ℤ) * (bias : ℤ) * (bias : ℤ) = ∑ _j ∈ range d, (bias : ℤ) * (bias : ℤ) := by
    simp [mul_assoc]
  rw [h]
  push_cast
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold value; ring

/-! ## Expanding sparse data at elaboration time

Store each row as one natural number. Its low d bits mark nonzero entries.
The remaining bits store those entries, biased by 2^51, in 52-bit fields
in increasing column order. Expand into ordinary numeric literals before
kernel checking. No proof relies on this encoding or on the expander.
-/
namespace Data
open Lean

private def expand (d x : ℕ) (rev : Bool) : ℕ := Id.run do
  let mut digits := x >>> d
  let mut row := 0
  for j in [:d] do
    let mut e := bias
    if x.testBit j then
      e := digits % (2*bias)
      digits := digits >>> 52
    let k := if rev then d-1-j else j
    row := row ||| (e <<< (112*k))
  return row

/-- A balanced tree of boolean conditionals indexed by the row number. -/
def code (xs : Array ℕ) (rev := false) : Expr :=
  let ty := mkConst ``Nat
  let rec tree (start : ℕ) : ℕ → Expr
    | 0 => mkRawNatLit (expand xs.size (xs[start]?.getD 0) rev)
    | h+1 =>
      let mid := start + 2^h
      let cond := mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
      mkApp4 (mkConst ``_root_.cond [.succ .zero]) ty cond (tree start h) (tree mid h)
  mkLambda `i .default ty (tree 0 xs.size.log2)

def rows (xs : Array ℕ) : Expr :=
  mkApp2 (mkConst ``Rows.mk) (code xs) (code xs true)

end Data

end Theory.KitaevPacking
