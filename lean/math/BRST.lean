import Mathlib
import math.Irreducible

/-!
# Off-shell BRST differential on local gauge polynomials

Use an associative matrix algebra over graded coefficients. Keep
the order of every product. The differential acts on syntax and is
evaluated in any algebra with commuting even spacetime derivatives.
In particular nilpotence is a conclusion on every local polynomial,
including derivatives and external sources.
-/

namespace Theory.BRST
noncomputable section
variable {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]

/-- A and c are the connection and ghost. The antighost and auxiliary
field are a BRST doublet. K and L are independent external sources. -/
inductive Generator (n : ℕ)
  | A (i : Fin n) | c | bar | b | K (i : Fin n) | L

inductive Term (n : ℕ)
  | zero
  | atom (a : Generator n)
  | neg (x : Term n)
  | scale (r : ℝ) (x : Term n)
  | add (x y : Term n)
  | mul (x y : Term n)
  | dx (i : Fin n) (x : Term n)

structure Model (n : ℕ) (R : Type*) [Ring R] [Algebra ℝ R] where
  val : Generator n → R
  d : Fin n → R →ₗ[ℝ] R
  leibniz : ∀ i x y, d i (x*y) = d i x * y + x * d i y
  mixed : ∀ i j x, d i (d j x) = d j (d i x)

open Term Generator

@[simp] def ev (M : Model n R) : Term n → R
  | zero => 0
  | atom a => M.val a
  | neg x => -ev M x
  | scale r x => r • ev M x
  | add x y => ev M x + ev M y
  | mul x y => ev M x * ev M y
  | dx i x => M.d i (ev M x)

def parity : Generator n → Bool
  | c | bar | K _ => true
  | _ => false

def twist : Term n → Term n
  | zero => zero
  | atom a => if parity a then neg (atom a) else atom a
  | neg x => neg (twist x)
  | scale r x => scale r (twist x)
  | add x y => add (twist x) (twist y)
  | mul x y => mul (twist x) (twist y)
  | dx i x => dx i (twist x)

/-- An odd directional derivative with values v on the fields. -/
def vary (v : Generator n → Term n) : Term n → Term n
  | zero => zero
  | atom a => v a
  | neg x => neg (vary v x)
  | scale r x => scale r (vary v x)
  | add x y => add (vary v x) (vary v y)
  | mul x y => add (mul (vary v x) y) (mul (twist x) (vary v y))
  | dx i x => dx i (vary v x)

/-- Matrix notation for Dc, −[c,c]/2, b and zero. -/
def rule : Generator n → Term n
  | A i => add (dx i (atom c)) (add (mul (atom (A i)) (atom c)) (neg (mul (atom c) (atom (A i)))))
  | c => neg (mul (atom c) (atom c))
  | bar => atom b
  | _ => zero

abbrev s : Term n → Term n := vary rule

variable (M : Model n R)

theorem parity_twice (p : Term n) : ev M (twist (twist p)) = ev M p := by
  induction p with
  | atom a => cases a <;> simp [twist,parity]
  | _ => simp_all only [twist,ev]

theorem odd (p : Term n) : ev M (s (twist p)) = -ev M (twist (s p)) := by
  induction p with
  | atom a =>
    cases a <;> simp [s,rule,vary,twist,parity]
    abel
  | _ => simp_all [s,vary,twist,smul_neg] <;> abel

theorem nil_field (a : Generator n) : ev M (s (rule a)) = 0 := by
  cases a <;> simp [s,vary,rule,twist,parity,M.leibniz] <;> noncomm_ring

theorem nilpotent (p : Term n) : ev M (s (s p)) = 0 := by
  induction p with
  | atom a => exact nil_field M a
  | mul x y hx hy =>
    simp only [s,vary,ev] at *
    rw [hx,hy,odd]
    noncomm_ring
  | _ => simp_all [s,vary]


def cov (i : Fin n) (x : R) := M.d i x + (M.val (A i)*x - x*M.val (A i))

/-- The obstruction to nilpotence on the gauge potential determines the
ghost law up to a covariantly constant mode. The local choice cancels it
identically, with no assumption on zero modes. -/
theorem obstruction (v : Generator n → Term n) (hv : ∀ i, v (A i) = rule (A i))
    (i : Fin n) :
    ev M (vary v (rule (A i))) =
      cov M i (ev M (v c) + M.val c * M.val c) := by
  simp [rule,vary,twist,parity,hv,cov,M.leibniz]
  noncomm_ring

def curvature (i j : Fin n) :=
  add (add (dx i (atom (A j))) (neg (dx j (atom (A i)))))
    (add (mul (atom (A i)) (atom (A j))) (neg (mul (atom (A j)) (atom (A i)))))

theorem covariance (i j : Fin n) :
    ev M (s (curvature i j)) =
      ev M (curvature i j) * M.val c - M.val c * ev M (curvature i j) := by
  simp [curvature,s,rule,vary,twist,parity,M.leibniz,M.mixed i j]
  noncomm_ring

theorem even_curvature (i j : Fin n) :
    ev M (twist (curvature i j)) = ev M (curvature i j) := by
  simp [twist,curvature,parity]


end
end Theory.BRST
