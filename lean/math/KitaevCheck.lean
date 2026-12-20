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

def mirror (d : ℕ) (X : Rows) (i j : ℕ) : Bool :=
  decide (digit (X.fwd i) j < 2*bias) &&
    (digit (X.fwd i) j == digit (X.rev i) (d-1-j))

def testA (k : ℕ) (A : Rows) : Bool :=
  square (dim k) fun i j =>
    mirror (dim k) A i j &&
    (A.entry i j == A.entry j i) &&
    (A.entry (flip i) j == -A.entry i (flip j)) &&
    (phase (k+1) i * A.entry i j == -(A.entry i j * phase (k+1) j)) &&
    (phase k i * A.entry i j == -(A.entry i j * phase k j))

/-- Packed charge rows, correction on k sites, and a Gram factor. -/
structure Endpoint where
  q : Code
  b : Code
  gram : Rows

def correction (k : ℕ) (B : Code) (i j : ℕ) : ℤ :=
  (if i / halfDim k = j / halfDim k then
    value (B (i % halfDim k)) (j % halfDim k) else 0) -
  (if i % 2 = j % 2 then value (B (i/2)) (j/2) else 0)

def testData (k : ℕ) (t : ℤ) (C : Endpoint) : Bool :=
  square (halfDim k) (fun i j => value (C.b i) j == value (C.b j) i) &&
  square (dim k) fun i j =>
    mirror (dim k) C.gram i j &&
    decide (digit (C.q i) j < 2*bias) &&
    (value (C.q i) j == localQ t (k+1) i j)

/-- The local inequality after clearing 2 times the charge denominator and
subtracting one identity in the original units. -/
def target (k : ℕ) (A : Rows) (C : Endpoint) (i j : ℕ) : ℤ :=
  dot (dim k) (C.q i) (A.rev j) + dot (dim k) (C.q j) (A.rev i) +
    200000 * (correction k C.b i j - (if i = j then 1 else 0))

def scale : ℤ := 4294967296
def tolerance : ℕ := 72057594037927936

def testGram (k : ℕ) (A : Rows) (C : Endpoint) : Bool :=
  square (dim k) fun i j =>
    decide ((scale * (target k A C i j - (if i = j then scale else 0)) -
      dot (dim k) (C.gram.fwd i) (C.gram.rev j)).natAbs ≤ tolerance)

end Theory.KitaevCheck
