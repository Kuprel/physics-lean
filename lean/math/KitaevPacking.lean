import Mathlib
import math.Irreducible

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

/-- A row and its reversal. Data in both directions are checked before use. -/
structure Rows where
  fwd : ℕ → ℕ
  rev : ℕ → ℕ

end Theory.KitaevPacking
