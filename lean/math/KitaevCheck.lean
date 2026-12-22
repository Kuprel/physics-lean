import math.KitaevPacking

/-!
# Finite integer tests for the interacting Kitaev chain

The matrices use little-endian bit strings, with site zero at the low bit.
The checker tests an odd operator A, then two endpoint inequalities with
the same A. All computations in the certificate proofs are kernel reductions.
-/

set_option autoImplicit false

namespace Theory.KitaevCheck

open KitaevPacking

abbrev Code := ℕ → ℕ

/-- The dimension is twice the dimension of the block carrying B. -/
def halfDim (k : ℕ) := 2^k
def dim (k : ℕ) := 2^(k+1)

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_eq {p : ℕ → Bool} {n : ℕ} :
    every p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun h i hi => if e : i = n then e ▸ h.1 else h.2 i (by omega),
      fun h => ⟨h n n.lt_succ_self, fun i hi => h i (by omega)⟩⟩

def square (d : ℕ) (p : ℕ → ℕ → Bool) : Bool :=
  every (fun i => every (p i) d) d

theorem square_eq {d : ℕ} {p : ℕ → ℕ → Bool} :
    square d p = true ↔ ∀ i < d, ∀ j < d, p i j = true := by
  simp only [square, every_eq]

def sign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

def phase : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, i => sign i * phase n (i/2)

def flip (i : ℕ) := 2*(i/2) + (1 - i%2)

def headX (i j : ℕ) : ℤ :=
  if i/2 = j/2 then (if i%2 = j%2 then 0 else 1) else 0

/-- The restricted supercharge, multiplied by 100000. Here t = 100000α. -/
def localQ (t : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, i, j =>
    if i%2 = j%2 then
      sign i * localQ t n (i/2) (j/2) + t * headX (i/2) (j/2)
    else if i/2 = j/2 then 100000-t else 0

/-- Packed charge rows, correction on k sites, and a Gram factor. -/
structure Endpoint where
  q : Code
  b : Code
  gram : Rows

end Theory.KitaevCheck
