import math.WilsonLevelMid
import math.WilsonLevelFine
import math.WilsonBendLevel
import math.WilsonOneSide
import math.WilsonSlipCost
import math.WilsonTwist
/-!
# The bounds for the thick lines, with constants which do not depend on the number of colours

Let B = 2m+1 and x = λ. All bounds for the lines of level i are bounds in the normalised norm of level n, that is for the
exponent p = 2^(n+1), and they hold if (2^n)^8 λ B^i is small (`Fit`).

* `Tame`: the plaquettes of the lines of type a and level i are at most C₀ (2^n)² √(λ B^i).
* `Slips`: a line of level J and the line in the next slice differ by at most C 2^n √λ.
* `Turned`: the lines of type a and the symmetric lines of level i differ by at most D (2^n)^6 λ B^i.

`plaq`, `dragged` and `skewed` are the matrices whose norms are bounded.
-/

set_option autoImplicit false

namespace Theory.WilsonFineLine
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonSlip
open Theory.WilsonTwist Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The difference of the two transports around a plaquette. -/
def plaq (x : Cell → Uni N) (v : Axis → ℤ) (c c' : Axis) : Matrix N N ℂ :=
  ((x (v,c) * x (v + unit c,c') : Uni N) : Matrix N N ℂ) - ((x (v,c') * x (v + unit c',c) : Uni N) : Matrix N N ℂ)

theorem level_plaq (n : ℕ) (x : Cell → Uni N) (v : Axis → ℤ) (c c' : Axis) :
    level n (plaq x v c c') = curl n x v c c' := rfl

theorem plaq_self (x : Cell → Uni N) (v : Axis → ℤ) (c : Axis) : plaq x v c c = 0 := sub_self _

theorem plaq_cont (v : Axis → ℤ) (c c' : Axis) : Continuous fun x : Cell → Uni N => plaq x v c c' := by
  have k (e f : Cell) : Continuous fun x : Cell → Uni N => ((x e * x f : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply e).mul (continuous_apply f))
  exact (k _ _).sub (k _ _)

/-- The difference of a line of type a and the line at the height s, carried back by the poles. -/
def dragged (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (s : ℤ) : Matrix N N ℂ :=
  (cord (others a) m j y X c : Matrix N N ℂ) - ((poles a m j y X s * cord (others a) m j y (X + s • unit a) c *
    (poles a m j y (X + wide m ^ j • unit c) s)⁻¹ : Uni N) : Matrix N N ℂ)

theorem dragged_cont (a c : Axis) (m j : ℕ) (X : Axis → ℤ) (s : ℤ) :
    Continuous fun y : Cell → Uni N => dragged a c m j y X s :=
  (continuous_subtype_val.comp (cord_cont _ _ _ _ _)).sub (continuous_subtype_val.comp
    (((poles_cont _ _ _ _ _).mul (cord_cont _ _ _ _ _)).mul (poles_cont _ _ _ _ _).inv))

/-- The difference of a line of type a, in the gauge of the symmetric lines, and the symmetric line. -/
def skewed (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) : Matrix N N ℂ :=
  (twist a m j c y X : Matrix N N ℂ) - (hub m j c y X : Matrix N N ℂ)

theorem skewed_cont (a c : Axis) (m j : ℕ) (X : Axis → ℤ) : Continuous fun y : Cell → Uni N => skewed a c m j y X :=
  (continuous_subtype_val.comp (WilsonTwistStep.twist_cont a m j X c)).sub
    (continuous_subtype_val.comp (WilsonTwistStep.hub_cont m j X c))

end

/-! ## The exponents -/

/-- The bounds for the lines of level i hold for the norm of level n. -/
def Fit (m : ℕ) (ε x : ℝ) (i n : ℕ) : Prop := (2^n:ℝ)^8 * (x*(2*m+1)^i) ≤ ε

section
variable {m i j n l : ℕ} {ε ε' x : ℝ}

theorem Fit.mono (h : Fit m ε x i n) (k : ε ≤ ε') : Fit m ε' x i n := h.trans k

/-- A smaller exponent. -/
theorem Fit.lower (h : Fit m ε x i n) (x0 : 0 ≤ x) (k : l ≤ n) : Fit m ε x i l := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two k) 8

/-- For l lower levels the exponent may be multiplied by 2^(2l), and at the top there is room for 2^r. -/
theorem Fit.down {t r : ℕ} (hm : 2^40 ≤ 2*m+1) (x0 : 0 ≤ x) (h : Fit m (8^8*ε) x (i+t) n)
    (k : l ≤ n + r) (hr : 24 + 8*r ≤ 40*t) : Fit m ε x i l := by
  have B : ((2:ℝ)^40) ≤ 2*m+1 := by exact_mod_cast hm
  have B0 : (0:ℝ) < 2*m+1 := by positivity
  unfold Fit at h ⊢
  have a : ((2:ℝ)^l)^8 ≤ (2^n)^8 * 2^(8*r) := by
    calc ((2:ℝ)^l)^8 ≤ (2^(n+r))^8 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two k) 8
      _ = _ := by rw [pow_add,mul_pow,← pow_mul 2 r 8,mul_comm r 8]
  have b : (2:ℝ)^(24+8*r) ≤ (2*m+1)^t := by
    calc (2:ℝ)^(24+8*r) ≤ 2^(40*t) := pow_le_pow_right₀ one_le_two hr
      _ = (2^40)^t := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) B t
  have c : (2^n:ℝ)^8 * (x*(2*m+1)^i) * (2*m+1)^t ≤ 8^8*ε := by
    refine le_trans (le_of_eq ?_) h
    rw [pow_add]
    ring
  have X0 : 0 ≤ (2^n:ℝ)^8 * (x*(2*m+1)^i) := by positivity
  have d := (mul_le_mul_of_nonneg_left b X0).trans c
  have e : (2:ℝ)^(24+8*r) = 8^8 * 2^(8*r) := by
    rw [pow_add]
    norm_num
  rw [e] at d
  have f : (2^n:ℝ)^8 * (x*(2*m+1)^i) * 2^(8*r) ≤ ε := by
    have : (8:ℝ)^8 * ((2^n:ℝ)^8 * (x*(2*m+1)^i) * 2^(8*r)) ≤ 8^8 * ε := le_trans (le_of_eq (by ring)) d
    exact le_of_mul_le_mul_left this (by positivity)
  calc ((2:ℝ)^l)^8 * (x*(2*m+1)^i) ≤ (2^n)^8 * 2^(8*r) * (x*(2*m+1)^i) :=
        mul_le_mul_of_nonneg_right a (by positivity)
    _ = (2^n:ℝ)^8 * (x*(2*m+1)^i) * 2^(8*r) := by ring
    _ ≤ ε := f

/-- The exponent may be multiplied by 8 if the bound is multiplied by 8^8. -/
theorem Fit.up (h : Fit m ε x i n) (x0 : 0 ≤ x) (k : l ≤ n+3) : Fit m (8^8*ε) x i l := by
  unfold Fit at h ⊢
  have a : ((2:ℝ)^l)^8 ≤ 8^8 * (2^n)^8 := by
    calc ((2:ℝ)^l)^8 ≤ (2^(n+3))^8 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two k) 8
      _ = _ := by rw [pow_add]; ring
  calc ((2:ℝ)^l)^8 * (x*(2*m+1)^i) ≤ 8^8 * (2^n)^8 * (x*(2*m+1)^i) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = 8^8 * ((2^n)^8 * (x*(2*m+1)^i)) := by ring
    _ ≤ 8^8 * ε := mul_le_mul_of_nonneg_left h (by positivity)

/-- One level lower the exponent may be doubled. -/
theorem Fit.twice (hm : 2^40 ≤ 2*m+1) (x0 : 0 ≤ x) (h : Fit m ε x (i+1) n) : Fit m ε x i (n+1) := by
  have B : ((2:ℝ)^8) ≤ 2*m+1 := le_trans (by norm_num) (show (2:ℝ)^40 ≤ 2*m+1 by exact_mod_cast hm)
  unfold Fit at h ⊢
  have X0 : 0 ≤ (2^n:ℝ)^8 * (x*(2*m+1)^i) := by positivity
  calc ((2:ℝ)^(n+1))^8 * (x*(2*m+1)^i) = (2^n)^8 * (x*(2*m+1)^i) * 2^8 := by rw [pow_succ]; ring
    _ ≤ (2^n)^8 * (x*(2*m+1)^i) * (2*m+1) := mul_le_mul_of_nonneg_left B X0
    _ = (2^n)^8 * (x*(2*m+1)^(i+1)) := by rw [pow_succ]; ring
    _ ≤ ε := h

/-- The numbers x B^i are small. -/
theorem Fit.small (h : Fit m ε x i n) : (2^n:ℝ)^4 * √(x*(2*m+1)^i) ≤ √ε := by
  have e : (2^n:ℝ)^4 = √((2^n)^8) := by
    rw [show ((2:ℝ)^n)^8 = ((2^n)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [e,← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

end

/-! ## The statements for the lines of one level -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] [MeasurableSpace G]

/-- The plaquettes of the lines of level i are small in all norms which fit. -/
def Tame (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (C₀ ε x : ℝ) (i : ℕ) : Prop :=
  ∀ (a : Axis) (n : ℕ), Fit m ε x i n → ∀ v, ∀ c ∈ others a, ∀ c' ∈ others a,
    Fine P n (fun y => plaq (knits (others a) m i (field R y)) v c c') (C₀*((2^n)^2*√(x*(2*m+1)^i)))

/-- The lines of level J in two neighbouring slices. Here the exponent may be 8 times larger. -/
def Slips (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (C ε x : ℝ) (J : ℕ) : Prop :=
  ∀ a c : Axis, c ≠ a → ∀ n : ℕ, Fit m (8^8*ε) x J n → Fine P n (hitch R a c m J) (C*(2^n*√x))

/-- The difference of the two families of lines of level i is of the second order. -/
def Turned (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (D ε x : ℝ) (i : ℕ) : Prop :=
  ∀ (a c : Axis) (n : ℕ), Fit m ε x i n → ∀ X : Axis → ℤ,
    Fine P n (fun y => skewed a c m i (field R y) X) (D*((2^n)^6*(x*(2*m+1)^i)))

end

/-! ## Translations -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

theorem plaq_shift (Z v : Axis → ℤ) (x : Cell → Uni N) (c c' : Axis) :
    plaq (shift Z x) v c c' = plaq x (v + Z) c c' := by
  unfold plaq shift
  simp only [add_right_comm _ _ Z]

theorem dragged_shift (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (Z X : Axis → ℤ) (s : ℤ) :
    dragged a c m j (shift Z y) X s = dragged a c m j y (X + Z) s := by
  unfold dragged
  simp only [cord_shift,poles_shift,add_right_comm _ _ Z]

theorem skewed_shift (a c : Axis) (m j : ℕ) (y : Cell → Uni N) (Z X : Axis → ℤ) :
    skewed a c m j (shift Z y) X = skewed a c m j y (X + Z) := by
  unfold skewed
  rw [(WilsonTwist.twist_beam a m j c).move,(WilsonTwist.hub_beam m j c).move]

/-- The lines of a translated field. -/
theorem plaq_knits (A : Finset Axis) (m j : ℕ) (y : Cell → Uni N) (v w : Axis → ℤ) (c c' : Axis) :
    plaq (knits A m j (shift (wide m ^ j • w) y)) v c c' = plaq (knits A m j y) (v + w) c c' := by
  rw [knits_shift,plaq_shift]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The bounds do not change under translations.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fine_move (h : Limit R ν β P) {F : (Cell → Uni N) → Matrix N N ℂ} {n : ℕ}
    {A : ℝ} (k : Fine P n (fun y => F (field R y)) A) (Z : Axis → ℤ) :
    Fine P n (fun y => F (shift Z (field R y))) A :=
  k.comp (WilsonInfinite.shift_cont Z) (h.translate Z)

end
end
end Theory.WilsonFineLine
