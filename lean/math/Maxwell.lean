import Mathlib
import math.Curvature

/-!
# Maxwell's equations in curved spacetime, with no approximation

The file on forces finds Maxwell's equations for one wave in flat spacetime. This file writes them
in a curved spacetime. It proves the equation without a source and the consequences of the equation
with one, exactly and for an arbitrary metric. No field is assumed to be weak.

## The setting

The setting is the one of the file on curvature. The functions on one coordinate patch form a
commutative algebra `A` over the real numbers, with `n` commuting partial derivatives `δ`. A
connection is a family of matrices `Γ c`. A metric is a symmetric matrix `g` with a matrix
`ginv` such that `g * ginv = 1`. The dimension is arbitrary, and no sign condition is put on
the metric. Where a theorem needs the connection of the metric, it assumes that `Γ` is torsion
free and compatible with `g`. A metric has exactly one such connection, and Christoffel's
formula `leviCivita` gives it.

The potential is a covector `P`: one element of `A` for each index. The field of the potential
is the matrix `fieldStrength δ P`. Its entry `a`, `b` is the derivative of `P b` along `a`
minus the derivative of `P a` along `b`. The current of a field `F` is the covector
`current δ Γ ginv F`. It is the covariant divergence of `F` on its first index. Maxwell's
equation with a source says that the current of the field is the electric current of matter,
up to a constant that depends on the units and on the sign convention.

## What is proved

* `fieldStrength_antisymm`, `fieldStrength_eq_covariant`, `gauge_invariant`: the field is
  antisymmetric. It is the same whether it is built from partial derivatives or from covariant
  derivatives. It does not change when the gradient of a function is added to the potential.
* `homogeneous_maxwell` and `homogeneous_maxwell_covariant`: the equations without a source.
  For the field of a potential, the sum of derivatives over the three cyclic orders of the
  indices is zero, with partial derivatives and with covariant ones.
  `cyclic_covariant_eq_partial` says that the two sums agree for every antisymmetric field.
* `charge_conservation`: for every antisymmetric field in every geometry, the covariant
  divergence of the current is zero. `source_must_be_conserved` is the consequence: Maxwell's
  equation can hold only for a conserved source. `raise_current` and `covDiv_eq` write the
  current and the divergence with partial derivatives and the traces of the connection
  matrices.
* `stress_symm`, `stress_trace`, `stress_traceless_in_four_dimensions`: the energy and
  momentum of the field, `stress`, form a symmetric quantity. Its trace is the invariant of
  the field times one minus a quarter of the dimension. That is zero in four dimensions.
* `stress_divergence`: the exact balance law. For an antisymmetric field that obeys the
  equations without a source, the divergence of the energy and momentum is the current
  contracted with the field. This is how the Lorentz force appears.
* `lorentz_force_from_field_equations`: if Einstein's equation holds with the field and
  something else `M` as the source, then the divergence of `M` is minus the current contracted
  with the field. `field_alone` is the case where there is nothing else.
* `ricci_identity` and `current_commuted_form`: two covariant derivatives of a covector fail
  to commute by the Riemann tensor. So the current of the field of a potential is the wave
  operator on the potential, minus the gradient of its divergence, minus the Ricci tensor
  applied to it.
* `gauge_variation`, `curvedCandidate_gauge_invariant`, `current_eq_curvedCandidate`: the
  exact change, under a change of gauge, of a family of equations with four free numbers. The
  member of the family that is Maxwell's equation is gauge invariant in every geometry.
* `curved_maxwell_unique`: up to an overall factor it is the only member of the family that
  is gauge invariant in every geometry. The proof uses the flat line and a curved space of
  three dimensions with polynomial entries.
* `flat_current_eq_candidate` and `flat_curvedCandidate_eq_candidate1`: in flat spacetime,
  for one wave, the current and the family of this file reduce to the expressions of the file
  on forces, with a minus sign.
* `curved_example_has_current`: on the curved example of the file on curvature there is a
  potential whose field and current are both not zero. So the theorems are not empty.
* `charge_conservation_of_metric`, `stress_divergence_of_metric`,
  `current_commuted_form_of_metric`, `lorentz_force_of_metric`: the same laws for any
  symmetric metric with an inverse and its own connection. Nothing is assumed about the
  connection.
* `smooth_charge_conservation`, `smooth_homogeneous_maxwell`, `smooth_stress_divergence`,
  `smooth_current_commuted_form`: the same laws for smooth fields on `ℝⁿ`, with the connection
  that Christoffel's formula gives.

## What is not here

Each theorem is a statement in one coordinate patch. A space that needs several patches, and
the fact that these objects do not depend on the choice of coordinates, are not treated. The
file does not prove that a field that obeys the equations without a source comes from a
potential. It does not prove that solutions exist. It does not prove that every equation with
two derivatives belongs to the family with four numbers. The curved law is not derived from
the flat law by a principle of equivalence. What is proved instead is that the curved law has
the flat law as its flat limit, and that inside the family gauge invariance alone fixes the
curvature term.
-/

open Matrix

namespace Theory.Maxwell

open Theory.Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-! ## Bookkeeping -/

omit [CommRing A] [Algebra ℝ A] in
/-- A symmetric matrix, entry by entry. -/
theorem entry_symm {M : Matrix (Fin n) (Fin n) A} (h : Mᵀ = M) (i j : Fin n) :
    M i j = M j i := by
  have := congrFun (congrFun h j) i
  rwa [Matrix.transpose_apply] at this

omit [Algebra ℝ A] in
/-- An antisymmetric matrix, entry by entry. -/
theorem entry_antisymm {M : Matrix (Fin n) (Fin n) A} (h : Mᵀ = -M) (i j : Fin n) :
    M i j = -M j i := by
  have := congrFun (congrFun h j) i
  rwa [Matrix.transpose_apply, Matrix.neg_apply] at this

/-- A double sum of terms that change sign when the two indices are swapped is zero. -/
theorem sum_antisymm_eq_zero (X : Fin n → Fin n → A) (hX : ∀ a b, X a b = -X b a) :
    ∑ a, ∑ b, X a b = 0 := by
  apply Curvature.eq_zero_of_eq_neg
  calc ∑ a, ∑ b, X a b = ∑ a, ∑ b, X b a := Finset.sum_comm
    _ = ∑ a, ∑ b, -X a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hX b a
    _ = -∑ a, ∑ b, X a b := by simp only [Finset.sum_neg_distrib]

omit [Algebra ℝ A] in
/-- A sum of products of matching entries is a trace. -/
theorem sum_mul_eq_trace (X Y : Matrix (Fin n) (Fin n) A) :
    ∑ e, ∑ d, X e d * Y e d = Matrix.trace (X * Yᵀ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-! ## The field of a potential -/

variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)

/-- The field strength of a potential `P`. Its entry `a`, `b` is the derivative of `P b` along
`a` minus the derivative of `P a` along `b`. No metric and no connection enter. -/
def fieldStrength (P : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  fun a b => δ a (P b) - δ b (P a)

/-- The entries of the field strength. -/
@[simp] theorem fieldStrength_apply (P : Fin n → A) (a b : Fin n) :
    fieldStrength δ P a b = δ a (P b) - δ b (P a) := rfl

/-- The field strength changes sign when its two indices are swapped. -/
theorem fieldStrength_antisymm (P : Fin n → A) :
    (fieldStrength δ P)ᵀ = -fieldStrength δ P := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, fieldStrength_apply, neg_sub]

/-- The covariant derivative of a covector `P` along the direction `e`. -/
def nablaCo (e : Fin n) (P : Fin n → A) (a : Fin n) : A :=
  δ e (P a) - ∑ f, (Γ e) f a * P f

/-- **The field strength does not see the connection.** For a torsion-free connection, the
field built from covariant derivatives equals the field built from partial derivatives. So the
field of a potential is the same in every geometry. -/
theorem fieldStrength_eq_covariant (htf : TorsionFree Γ) (P : Fin n → A) (a b : Fin n) :
    fieldStrength δ P a b = nablaCo δ Γ a P b - nablaCo δ Γ b P a := by
  have h : ∑ f, (Γ a) f b * P f = ∑ f, (Γ b) f a * P f :=
    Finset.sum_congr rfl fun f _ => by rw [htf a f b]
  simp only [fieldStrength_apply, nablaCo, h]
  ring

/-- The gradient of a function, as a covector. -/
def grad (χ : A) : Fin n → A := fun a => δ a χ

/-- **Gauge invariance.** Adding the gradient of any function to the potential does not
change the field. -/
theorem gauge_invariant (hδ : Commuting δ) (P : Fin n → A) (χ : A) :
    fieldStrength δ (P + grad δ χ) = fieldStrength δ P := by
  ext a b
  simp only [fieldStrength_apply, Pi.add_apply, grad, map_add]
  rw [hδ a b χ]
  abel

/-! ## The equations without a source -/

/-- **The homogeneous Maxwell equations.** For the field of a potential, the derivatives summed
over the three cyclic orders of the indices cancel. This is Faraday's law together with the
absence of magnetic charge, and no metric enters. -/
theorem homogeneous_maxwell (hδ : Commuting δ) (P : Fin n → A) (a b c : Fin n) :
    δ a (fieldStrength δ P b c) + δ b (fieldStrength δ P c a) + δ c (fieldStrength δ P a b)
      = 0 := by
  simp only [fieldStrength_apply, map_sub]
  rw [hδ a b (P c), hδ a c (P b), hδ b c (P a)]
  abel

/-- For a torsion-free connection and an antisymmetric field, the cyclic sum of covariant
derivatives equals the cyclic sum of partial derivatives. The connection drops out. -/
theorem cyclic_covariant_eq_partial (htf : TorsionFree Γ) (F : Matrix (Fin n) (Fin n) A)
    (hF : Fᵀ = -F) (a b c : Fin n) :
    nablaLow δ Γ a F b c + nablaLow δ Γ b F c a + nablaLow δ Γ c F a b
      = δ a (F b c) + δ b (F c a) + δ c (F a b) := by
  have hA := entry_antisymm hF
  have key : ∀ x y z : Fin n, ((Γ x)ᵀ * F) y z + (F * Γ y) z x = 0 := by
    intro x y z
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [htf x f y, hA f z]
    ring
  simp only [nablaLow, Matrix.sub_apply, dMat_apply]
  linear_combination -key a b c - key b c a - key c a b

/-- **The homogeneous Maxwell equations in covariant form.** In any geometry with a
torsion-free connection, the covariant derivatives of the field of a potential, summed over
the three cyclic orders, cancel. -/
theorem homogeneous_maxwell_covariant (hδ : Commuting δ) (htf : TorsionFree Γ)
    (P : Fin n → A) (a b c : Fin n) :
    nablaLow δ Γ a (fieldStrength δ P) b c + nablaLow δ Γ b (fieldStrength δ P) c a
      + nablaLow δ Γ c (fieldStrength δ P) a b = 0 := by
  rw [cyclic_covariant_eq_partial δ Γ htf _ (fieldStrength_antisymm δ P)]
  exact homogeneous_maxwell δ hδ P a b c

/-! ## The equation with a source, and why charge is conserved -/

variable (g ginv : Matrix (Fin n) (Fin n) A)

/-- The current of a field: the covariant divergence of the field, taken on its first index.
Maxwell's equation with a source says that this equals the electric current. -/
def current (F : Matrix (Fin n) (Fin n) A) (d : Fin n) : A :=
  divergence δ Γ ginv F d

/-- The covariant divergence of a covector. -/
def covDiv (J : Fin n → A) : A :=
  ∑ d, ∑ e, ginv d e * nablaCo δ Γ e J d

omit [Algebra ℝ A] in
/-- For a torsion-free connection, the symbols with the upper index summed against the first
lower index are the traces of the connection matrices. -/
theorem sum_symbols_eq_trace (htf : TorsionFree Γ) (f : Fin n) :
    ∑ e, (Γ e) e f = Matrix.trace (Γ f) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun e _ => htf e e f

/-- The traces of the connection matrices of a metric connection have symmetric derivatives.
This is the statement that the curvature matrix has zero trace. -/
theorem trace_symbols_closed (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (c d : Fin n) :
    δ c (Matrix.trace (Γ d)) = δ d (Matrix.trace (Γ c)) := by
  have h := curvature_trace_zero δ Γ g ginv hδ hg hinv hc c d
  simp only [curvature, Matrix.trace_sub, Matrix.trace_add, ← Curvature.map_trace] at h
  rw [Matrix.trace_mul_comm (Γ c) (Γ d)] at h
  linear_combination h

/-- Raising both indices with the inverse metric commutes with the covariant derivative. -/
theorem raise_nablaLow (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (e : Fin n)
    (S : Matrix (Fin n) (Fin n) A) :
    dMat (δ e) (ginv * S * ginv) + Γ e * (ginv * S * ginv) + ginv * S * ginv * (Γ e)ᵀ
      = ginv * nablaLow δ Γ e S * ginv := by
  rw [dMat_mul, dMat_mul, dMat_inverse δ Γ g ginv hinv hc e]
  simp only [nablaLow]
  noncomm_ring

omit [Algebra ℝ A] in
/-- An antisymmetric quantity stays antisymmetric when both indices are raised. -/
theorem raised_antisymm (hg : gᵀ = g) (hinv : g * ginv = 1) (F : Matrix (Fin n) (Fin n) A)
    (hF : Fᵀ = -F) : (ginv * F * ginv)ᵀ = -(ginv * F * ginv) := by
  rw [transpose_mul, transpose_mul, inverse_symm g ginv hg hinv, hF]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- The divergence of an antisymmetric quantity with two upper indices needs only the traces
of the connection matrices. -/
theorem contract_upper (htf : TorsionFree Γ) (U : Matrix (Fin n) (Fin n) A) (hU : Uᵀ = -U)
    (c : Fin n) :
    ∑ e, (dMat (δ e) U + Γ e * U + U * (Γ e)ᵀ) e c
      = ∑ e, δ e (U e c) + ∑ f, Matrix.trace (Γ f) * U f c := by
  have hA : ∑ e, (Γ e * U) e c = ∑ f, Matrix.trace (Γ f) * U f c := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← sum_symbols_eq_trace Γ htf f, Finset.sum_mul]
  have hB : ∑ e, (U * (Γ e)ᵀ) e c = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine sum_antisymm_eq_zero _ fun e f => ?_
    show U e f * (Γ e) c f = -(U f e * (Γ f) c e)
    rw [entry_antisymm hU e f, htf e c f]
    ring
  simp only [Matrix.add_apply, dMat_apply, Finset.sum_add_distrib, hA, hB, add_zero]

/-- The current with its index raised, written with partial derivatives of the raised
field. -/
theorem raise_current (htf : TorsionFree Γ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F) (c : Fin n) :
    ∑ d, ginv c d * current δ Γ ginv F d
      = ∑ e, δ e ((ginv * F * ginv) e c)
        + ∑ f, Matrix.trace (Γ f) * (ginv * F * ginv) f c := by
  have hs := entry_symm (inverse_symm g ginv hg hinv)
  have h1 : ∑ d, ginv c d * current δ Γ ginv F d
      = ∑ e, (ginv * nablaLow δ Γ e F * ginv) e c := by
    have eL : ∑ d, ginv c d * current δ Γ ginv F d
        = ∑ d, ∑ b, ∑ e, ginv c d * (ginv b e * nablaLow δ Γ e F b d) := by
      simp only [current, divergence, Finset.mul_sum]
    have eR : ∑ e, (ginv * nablaLow δ Γ e F * ginv) e c
        = ∑ e, ∑ d, ∑ b, ginv e b * nablaLow δ Γ e F b d * ginv d c := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [eL, eR]
    calc ∑ d, ∑ b, ∑ e, ginv c d * (ginv b e * nablaLow δ Γ e F b d)
        = ∑ d, ∑ e, ∑ b, ginv c d * (ginv b e * nablaLow δ Γ e F b d) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ e, ∑ d, ∑ b, ginv c d * (ginv b e * nablaLow δ Γ e F b d) := Finset.sum_comm
      _ = ∑ e, ∑ d, ∑ b, ginv e b * nablaLow δ Γ e F b d * ginv d c :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun b _ => by rw [hs c d, hs b e]; ring
  rw [h1]
  simp only [← raise_nablaLow δ Γ g ginv hinv hc]
  exact contract_upper δ Γ htf (ginv * F * ginv) (raised_antisymm g ginv hg hinv F hF) c

/-- The covariant divergence of a covector, written with partial derivatives of the raised
covector. -/
theorem covDiv_eq (htf : TorsionFree Γ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (J : Fin n → A) :
    covDiv δ Γ ginv J
      = ∑ e, δ e (∑ d, ginv e d * J d) + ∑ f, Matrix.trace (Γ f) * ∑ d, ginv f d * J d := by
  have hs := entry_symm (inverse_symm g ginv hg hinv)
  have hd : ∀ e d, δ e (ginv e d)
      = -∑ f, (Γ e) e f * ginv f d - ∑ f, ginv e f * (Γ e) d f := by
    intro e d
    have h := congrFun (congrFun (dMat_inverse δ Γ g ginv hinv hc e) e) d
    simpa only [dMat_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply] using h
  have pt : ∀ e d, δ e (ginv e d * J d) = ginv e d * δ e (J d)
      - (∑ f, (Γ e) e f * ginv f d) * J d - (∑ f, ginv e f * (Γ e) d f) * J d := by
    intro e d
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd]
    ring
  have h1 : ∑ e, δ e (∑ d, ginv e d * J d)
      = ∑ e, ∑ d, ginv e d * δ e (J d) - ∑ e, ∑ d, (∑ f, (Γ e) e f * ginv f d) * J d
        - ∑ e, ∑ d, (∑ f, ginv e f * (Γ e) d f) * J d := by
    simp only [map_sum, pt, Finset.sum_sub_distrib]
  have h2 : ∑ e, ∑ d, (∑ f, (Γ e) e f * ginv f d) * J d
      = ∑ f, Matrix.trace (Γ f) * ∑ d, ginv f d * J d := by
    calc ∑ e, ∑ d, (∑ f, (Γ e) e f * ginv f d) * J d
        = ∑ e, ∑ f, (Γ e) e f * ∑ d, ginv f d * J d := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ f, (∑ e, (Γ e) e f) * ∑ d, ginv f d * J d := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = ∑ f, Matrix.trace (Γ f) * ∑ d, ginv f d * J d := by
          simp only [sum_symbols_eq_trace Γ htf]
  have h3 : covDiv δ Γ ginv J = ∑ e, ∑ d, ginv e d * δ e (J d)
      - ∑ e, ∑ d, (∑ f, ginv e f * (Γ e) d f) * J d := by
    simp only [covDiv, nablaCo, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by rw [hs d e]
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
        rw [hs f e]; ring
  linear_combination h3 - h1 + h2

/-- The cancellation behind charge conservation. Take an antisymmetric quantity `U` with two
upper indices and a covector `t` whose derivatives are symmetric. Then the divergence of the
divergence of `U`, both written with `t`, is zero. -/
theorem double_divergence_cancel (hδ : Commuting δ) (U : Matrix (Fin n) (Fin n) A)
    (hU : Uᵀ = -U) (t : Fin n → A) (ht : ∀ c f, δ c (t f) = δ f (t c)) :
    ∑ e, δ e (∑ x, δ x (U x e) + ∑ f, t f * U f e)
      + ∑ e, t e * (∑ x, δ x (U x e) + ∑ f, t f * U f e) = 0 := by
  have hA := entry_antisymm hU
  have h1 : ∑ e, ∑ x, δ e (δ x (U x e)) = 0 := by
    refine sum_antisymm_eq_zero _ fun e x => ?_
    show δ e (δ x (U x e)) = -δ x (δ e (U e x))
    rw [hA x e, map_neg, map_neg, hδ e x]
  have h2 : ∑ e, ∑ f, δ e (t f) * U f e = 0 := by
    refine sum_antisymm_eq_zero _ fun e f => ?_
    show δ e (t f) * U f e = -(δ f (t e) * U e f)
    rw [hA f e, ht e f]
    ring
  have h5 : ∑ e, ∑ f, t e * (t f * U f e) = 0 := by
    refine sum_antisymm_eq_zero _ fun e f => ?_
    show t e * (t f * U f e) = -(t f * (t e * U e f))
    rw [hA f e]
    ring
  have h34 : ∑ e, ∑ f, t f * δ e (U f e) + ∑ e, ∑ x, t e * δ x (U x e) = 0 := by
    have h : ∑ e, ∑ x, t e * δ x (U x e) = -∑ e, ∑ f, t f * δ e (U f e) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hA a b, map_neg, mul_neg]
    rw [h, add_neg_cancel]
  have pt : ∀ e, δ e (∑ x, δ x (U x e) + ∑ f, t f * U f e)
      = ∑ x, δ e (δ x (U x e)) + (∑ f, δ e (t f) * U f e + ∑ f, t f * δ e (U f e)) := by
    intro e
    have h : ∀ f, δ e (t f * U f e) = δ e (t f) * U f e + t f * δ e (U f e) := by
      intro f
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_add, map_sum, map_sum]
    simp only [h, Finset.sum_add_distrib]
  have pt2 : ∀ e, t e * (∑ x, δ x (U x e) + ∑ f, t f * U f e)
      = ∑ x, t e * δ x (U x e) + ∑ f, t e * (t f * U f e) := by
    intro e
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [pt, pt2, Finset.sum_add_distrib]
  linear_combination h1 + h2 + h34 + h5

/-- **Charge is conserved, in every geometry.** For a metric with its torsion-free compatible
connection and any antisymmetric field, the covariant divergence of the current of the field
is zero. This is an identity, whatever the curvature of spacetime. -/
theorem charge_conservation (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (F : Matrix (Fin n) (Fin n) A)
    (hF : Fᵀ = -F) : covDiv δ Γ ginv (current δ Γ ginv F) = 0 := by
  rw [covDiv_eq δ Γ g ginv htf hg hinv hc]
  simp only [raise_current δ Γ g ginv htf hg hinv hc F hF]
  exact double_divergence_cancel δ hδ (ginv * F * ginv)
    (raised_antisymm g ginv hg hinv F hF) (fun f => Matrix.trace (Γ f))
    (fun c f => trace_symbols_closed δ Γ g ginv hδ hg hinv hc c f)

/-- **The source of Maxwell's equation must be conserved.** If a field solves Maxwell's
equation with the source `J`, then the covariant divergence of `J` is zero. -/
theorem source_must_be_conserved (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (F : Matrix (Fin n) (Fin n) A)
    (hF : Fᵀ = -F) (J : Fin n → A) (h : ∀ d, current δ Γ ginv F d = J d) :
    covDiv δ Γ ginv J = 0 := by
  have hJ : J = current δ Γ ginv F := funext fun d => (h d).symm
  rw [hJ]
  exact charge_conservation δ Γ g ginv hδ htf hg hinv hc F hF

/-! ## The energy and momentum of the field -/

/-- The invariant of the field: the field contracted with itself, both pairs of indices
joined by the inverse metric. -/
def invariant (F : Matrix (Fin n) (Fin n) A) : A :=
  Matrix.trace (Fᵀ * ginv * F * ginvᵀ)

omit [Algebra ℝ A] in
/-- The invariant written as a sum over four indices. -/
theorem invariant_eq_sum (F : Matrix (Fin n) (Fin n) A) :
    invariant ginv F = ∑ d, ∑ f, ∑ e, ∑ c, F c d * ginv c e * F e f * ginv d f := by
  simp only [invariant, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]

/-- The energy and momentum of the field. Its entry `a`, `b` is the field contracted with
itself on one pair of indices, minus a quarter of the metric times the invariant. -/
noncomputable def stress (F : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  F * ginv * Fᵀ - ((1 / 4 : ℝ) • invariant ginv F) • g

/-- The entries of the energy and momentum of the field. -/
theorem stress_apply (F : Matrix (Fin n) (Fin n) A) (a b : Fin n) :
    stress g ginv F a b
      = ∑ d, ∑ c, F a c * ginv c d * F b d - (1 / 4 : ℝ) • (invariant ginv F * g a b) := by
  simp only [stress, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul, smul_mul_assoc]

/-- The energy and momentum of the field form a symmetric quantity. -/
theorem stress_symm (hg : gᵀ = g) (hinv : g * ginv = 1) (F : Matrix (Fin n) (Fin n) A) :
    (stress g ginv F)ᵀ = stress g ginv F := by
  rw [stress, transpose_sub, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, inverse_symm g ginv hg hinv, hg, mul_assoc]

/-- **The trace of the energy and momentum.** It is the invariant of the field times one
minus a quarter of the dimension. -/
theorem stress_trace (hg : gᵀ = g) (hinv : g * ginv = 1) (F : Matrix (Fin n) (Fin n) A) :
    ∑ a, ∑ b, ginv a b * stress g ginv F a b = (1 - (n : ℝ) / 4) • invariant ginv F := by
  have hs := inverse_symm g ginv hg hinv
  have hinv' := inverse_left g ginv hinv
  have h1 : Matrix.trace (ginv * (F * ginv * Fᵀ)) = invariant ginv F := by
    rw [invariant, hs, show ginv * (F * ginv * Fᵀ) = ginv * F * ginv * Fᵀ by
      simp only [mul_assoc], Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have hn : ((1 / 4 : ℝ) • invariant ginv F) * (n : A) = ((n : ℝ) / 4) • invariant ginv F := by
    have h : (n : A) = (n : ℝ) • (1 : A) := by
      rw [Algebra.smul_def, mul_one, map_natCast]
    rw [h, mul_smul_comm, mul_one, smul_smul]
    congr 1
    ring
  rw [sum_inverse_eq_trace ginv hs, stress, mul_sub, Matrix.trace_sub, h1, Matrix.mul_smul,
    Matrix.trace_smul, hinv', Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hn, sub_smul,
    one_smul]

/-- **In four dimensions the energy and momentum of the field have zero trace.** This is the
mark of a field whose particle has no mass. -/
theorem stress_traceless_in_four_dimensions (g ginv F : Matrix (Fin 4) (Fin 4) A)
    (hg : gᵀ = g) (hinv : g * ginv = 1) :
    ∑ a, ∑ b, ginv a b * stress g ginv F a b = 0 := by
  rw [stress_trace g ginv hg hinv F]
  norm_num

/-- The product rule for the covariant derivative of two quantities joined by the inverse
metric. -/
theorem nablaLow_mul (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (e : Fin n)
    (S R : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e (S * ginv * R)
      = nablaLow δ Γ e S * ginv * R + S * ginv * nablaLow δ Γ e R := by
  simp only [nablaLow, dMat_mul, dMat_inverse δ Γ g ginv hinv hc e]
  noncomm_ring

/-- The covariant derivative commutes with swapping the two indices. -/
theorem nablaLow_transpose (e : Fin n) (S : Matrix (Fin n) (Fin n) A) :
    nablaLow δ Γ e Sᵀ = (nablaLow δ Γ e S)ᵀ := by
  simp only [nablaLow, transpose_sub, transpose_mul, transpose_transpose, dMat_transpose]
  abel

omit [Algebra ℝ A] in
/-- Bookkeeping: pull a matrix factor out of a sum against the inverse metric. -/
theorem sum_inverse_mul_right (X : Fin n → Matrix (Fin n) (Fin n) A)
    (G : Matrix (Fin n) (Fin n) A) (b : Fin n) :
    ∑ a, ∑ e, ginv a e * (X e * G) a b = ∑ c, (∑ a, ∑ e, ginv a e * X e a c) * G c b := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ a, ∑ e, ∑ c, ginv a e * (X e a c * G c b)
      = ∑ a, ∑ c, ∑ e, ginv a e * (X e a c * G c b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ginv a e * (X e a c * G c b) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ginv a e * X e a c * G c b := by simp only [mul_assoc]

/-- The derivative of the invariant of the field. -/
theorem invariant_derivative (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (F : Matrix (Fin n) (Fin n) A) (b : Fin n) :
    δ b (invariant ginv F)
      = ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ b F e d
        + ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ b F e d := by
  have hs := inverse_symm g ginv hg hinv
  have h0 : invariant ginv F = ∑ x, ∑ y, ginv x y * (Fᵀ * ginv * F) x y := by
    rw [sum_inverse_eq_trace ginv hs, invariant, hs, Matrix.trace_mul_comm]
  have c1 : Matrix.trace (ginv * ((nablaLow δ Γ b F)ᵀ * ginv * F))
      = Matrix.trace (ginv * F * ginv * (nablaLow δ Γ b F)ᵀ) := by
    rw [show ginv * ((nablaLow δ Γ b F)ᵀ * ginv * F)
      = ginv * (nablaLow δ Γ b F)ᵀ * (ginv * F) by simp only [mul_assoc],
      Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have c2 : Matrix.trace (ginv * (Fᵀ * ginv * nablaLow δ Γ b F))
      = Matrix.trace (ginv * F * ginv * (nablaLow δ Γ b F)ᵀ) := by
    rw [← Matrix.trace_transpose, Matrix.trace_mul_comm]
    simp only [transpose_mul, transpose_transpose, hs, mul_assoc]
  rw [h0, ← trace_nablaLow δ Γ g ginv hg hinv hc b, nablaLow_mul δ Γ g ginv hinv hc,
    nablaLow_transpose, sum_inverse_eq_trace ginv hs, mul_add, Matrix.trace_add, c1, c2,
    sum_mul_eq_trace]

/-- **The balance of energy and momentum, exact in every geometry.** For an antisymmetric
field that obeys the homogeneous equations, the divergence of its energy and momentum equals
the current of the field contracted with the field. The next section shows that this is minus
the Lorentz force on matter per unit volume. -/
theorem stress_divergence (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F)
    (hcyc : ∀ a b c, nablaLow δ Γ a F b c + nablaLow δ Γ b F c a + nablaLow δ Γ c F a b = 0)
    (b : Fin n) :
    divergence δ Γ ginv (stress g ginv F) b
      = ∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d := by
  have hse := entry_symm (inverse_symm g ginv hg hinv)
  have hUa := entry_antisymm (raised_antisymm g ginv hg hinv F hF)
  have hL : ∑ a, ∑ e, ginv a e * (nablaLow δ Γ e F * ginv * Fᵀ) a b
      = ∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d := by
    simp only [Matrix.mul_assoc]
    rw [sum_inverse_mul_right ginv (fun e => nablaLow δ Γ e F) (ginv * Fᵀ) b]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.transpose_apply, current, divergence]
    ring
  have hQ : ∑ a, ∑ e, ginv a e * (F * ginv * (nablaLow δ Γ e F)ᵀ) a b
      = ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ e F b d := by
    have e1 : ∀ e d, (ginv * F * ginv) e d = ∑ a, ginv a e * (F * ginv) a d := by
      intro e d
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [hse e a]
    have e2 : ∀ a e, (F * ginv * (nablaLow δ Γ e F)ᵀ) a b
        = ∑ d, (F * ginv) a d * nablaLow δ Γ e F b d := by
      intro a e
      rw [Matrix.mul_apply]
      rfl
    simp only [e1, e2, Finset.sum_mul, Finset.mul_sum]
    calc ∑ a, ∑ e, ∑ d, ginv a e * ((F * ginv) a d * nablaLow δ Γ e F b d)
        = ∑ e, ∑ a, ∑ d, ginv a e * ((F * ginv) a d * nablaLow δ Γ e F b d) :=
          Finset.sum_comm
      _ = ∑ e, ∑ d, ∑ a, ginv a e * ((F * ginv) a d * nablaLow δ Γ e F b d) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ e, ∑ d, ∑ a, ginv a e * (F * ginv) a d * nablaLow δ Γ e F b d := by
          simp only [mul_assoc]
  have hNb : ∀ e d, nablaLow δ Γ b F e d
      = nablaLow δ Γ e F b d - nablaLow δ Γ d F b e := by
    intro e d
    have h1 := hcyc e b d
    have h2 := entry_antisymm (nablaLow_antisymm δ Γ b F hF) e d
    have h3 := entry_antisymm (nablaLow_antisymm δ Γ d F hF) e b
    linear_combination -h1 + h2 + h3
  have hswap : ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ d F b e
      = -∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ e F b d := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hUa y x]
    ring
  have hW : ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ b F e d
      = ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ e F b d
        + ∑ e, ∑ d, (ginv * F * ginv) e d * nablaLow δ Γ e F b d := by
    simp only [hNb, mul_sub, Finset.sum_sub_distrib, hswap]
    ring
  have hdiv : divergence δ Γ ginv (stress g ginv F) b
      = (∑ a, ∑ e, ginv a e * (nablaLow δ Γ e F * ginv * Fᵀ) a b
        + ∑ a, ∑ e, ginv a e * (F * ginv * (nablaLow δ Γ e F)ᵀ) a b)
        - (1 / 4 : ℝ) • δ b (invariant ginv F) := by
    rw [stress, divergence_sub, divergence_smul_metric δ Γ g ginv hg hinv hc,
      Derivation.map_smul]
    congr 1
    simp only [divergence, nablaLow_mul δ Γ g ginv hinv hc, nablaLow_transpose,
      Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hdiv, hL, hQ, invariant_derivative δ Γ g ginv hg hinv hc F b, hW]
  module

/-- **The balance of energy and momentum for the field of a potential.** Here the homogeneous
equations hold by themselves, so nothing is assumed about the field. -/
theorem stress_divergence_of_potential (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A) (b : Fin n) :
    divergence δ Γ ginv (stress g ginv (fieldStrength δ P)) b
      = ∑ c, ∑ d, current δ Γ ginv (fieldStrength δ P) c * ginv c d * fieldStrength δ P b d :=
  stress_divergence δ Γ g ginv hg hinv hc (fieldStrength δ P) (fieldStrength_antisymm δ P)
    (homogeneous_maxwell_covariant δ Γ hδ htf P) b

/-- The same balance law, with the homogeneous equations given with partial derivatives. -/
theorem stress_divergence_of_closed (htf : TorsionFree Γ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F)
    (hcl : ∀ a b c, δ a (F b c) + δ b (F c a) + δ c (F a b) = 0) (b : Fin n) :
    divergence δ Γ ginv (stress g ginv F) b
      = ∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d :=
  stress_divergence δ Γ g ginv hg hinv hc F hF
    (fun a b c => by rw [cyclic_covariant_eq_partial δ Γ htf F hF]; exact hcl a b c) b

/-! ## Einstein's equation and Maxwell's equations together -/

/-- **Einstein's equation forces the Lorentz force law.** Let Einstein's equation hold, with
a cosmological constant, and with a source that is the energy and momentum of the field plus
the energy and momentum `M` of everything else. Then the divergence of `M` is minus the
current of the field contracted with the field: matter gains exactly what the field loses. -/
theorem lorentz_force_from_field_equations (hδ : Commuting δ) (htf : TorsionFree Γ)
    (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F)
    (hcyc : ∀ a b c, nablaLow δ Γ a F b c + nablaLow δ Γ b F c a + nablaLow δ Γ c F a b = 0)
    (Λ : A) (hΛ : ∀ e, δ e Λ = 0) (κ : ℝ) (hκ : κ ≠ 0) (M : Matrix (Fin n) (Fin n) A)
    (h : einstein δ Γ g ginv + Λ • g = κ • (stress g ginv F + M)) (b : Fin n) :
    divergence δ Γ ginv M b = -∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d := by
  have h0 := einstein_tensor_with_cosmological_constant_conserved δ Γ g ginv hδ htf hg hinv hc
    Λ hΛ b
  rw [h, divergence_smul_real, divergence_add,
    stress_divergence δ Γ g ginv hg hinv hc F hF hcyc b] at h0
  have h1 : (κ⁻¹ * κ) • (∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d
      + divergence δ Γ ginv M b) = 0 := by
    rw [mul_smul, h0, smul_zero]
  rw [inv_mul_cancel₀ hκ, one_smul] at h1
  linear_combination h1

/-- The same statement for the field of a potential. Nothing is assumed about the field. -/
theorem lorentz_force_of_potential (hδ : Commuting δ) (htf : TorsionFree Γ)
    (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A)
    (Λ : A) (hΛ : ∀ e, δ e Λ = 0) (κ : ℝ) (hκ : κ ≠ 0) (M : Matrix (Fin n) (Fin n) A)
    (h : einstein δ Γ g ginv + Λ • g = κ • (stress g ginv (fieldStrength δ P) + M))
    (b : Fin n) :
    divergence δ Γ ginv M b
      = -∑ c, ∑ d, current δ Γ ginv (fieldStrength δ P) c * ginv c d * fieldStrength δ P b d :=
  lorentz_force_from_field_equations δ Γ g ginv hδ htf hg hinv hc (fieldStrength δ P)
    (fieldStrength_antisymm δ P) (homogeneous_maxwell_covariant δ Γ hδ htf P) Λ hΛ κ hκ M h b

/-- **A field alone.** If the field is the only source in Einstein's equation, then the
current of the field contracted with the field is zero. -/
theorem field_alone (hδ : Commuting δ) (htf : TorsionFree Γ)
    (hg : gᵀ = g) (hinv : g * ginv = 1) (hc : Compatible δ Γ g)
    (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F)
    (hcyc : ∀ a b c, nablaLow δ Γ a F b c + nablaLow δ Γ b F c a + nablaLow δ Γ c F a b = 0)
    (Λ : A) (hΛ : ∀ e, δ e Λ = 0) (κ : ℝ) (hκ : κ ≠ 0)
    (h : einstein δ Γ g ginv + Λ • g = κ • stress g ginv F) (b : Fin n) :
    ∑ c, ∑ d, current δ Γ ginv F c * ginv c d * F b d = 0 := by
  have h' : einstein δ Γ g ginv + Λ • g = κ • (stress g ginv F + 0) := by rw [add_zero, h]
  have h0 := lorentz_force_from_field_equations δ Γ g ginv hδ htf hg hinv hc F hF hcyc Λ hΛ κ
    hκ 0 h' b
  have hz : divergence δ Γ ginv (0 : Matrix (Fin n) (Fin n) A) b = 0 := by
    simp only [divergence, nablaLow, dMat_zero, mul_zero, zero_mul, sub_zero,
      Matrix.zero_apply, Finset.sum_const_zero]
  rw [hz] at h0
  linear_combination h0

/-! ## The flat limit -/

omit [Algebra ℝ A] in
/-- The connection whose symbols are all zero is torsion free. -/
theorem zero_torsion_free : TorsionFree (0 : Fin n → Matrix (Fin n) (Fin n) A) :=
  fun _ _ _ => rfl

/-- The zero connection is compatible with the flat metric of special relativity. -/
theorem zero_compatible_flat (δ₄ : Fin 4 → Derivation ℝ A A) :
    Compatible δ₄ 0 (flat : Matrix (Fin 4) (Fin 4) A) := by
  intro c
  ext a b
  simp [flat_apply]

/-- **The flat limit is the equation of the file on forces.** Take flat spacetime, with the
zero connection, and a potential that is a constant pattern `a` times one wave `φ` with wave
vector `k`. Then the current of its field is minus the expression `candidate1 1 (-1)` that
`maxwell_unique` singles out in the file on forces, times the wave. -/
theorem flat_current_eq_candidate (δ₄ : Fin 4 → Derivation ℝ A A) (k a : Fin 4 → ℝ) (φ : A)
    (hφ : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ) (d : Fin 4) :
    current δ₄ 0 flat (fieldStrength δ₄ fun μ => a μ • φ) d
      = (-Forces.candidate1 1 (-1) k a d) • φ := by
  have hN : ∀ e b, nablaLow δ₄ 0 e (fieldStrength δ₄ fun μ => a μ • φ) b d
      = (-(a d * (k e * k b)) + a b * (k e * k d)) • φ := by
    intro e b
    simp only [nablaLow, Pi.zero_apply, transpose_zero, zero_mul, mul_zero, sub_zero,
      dMat_apply, fieldStrength_apply, map_sub, Derivation.map_smul, hφ, smul_smul,
      ← sub_smul]
    congr 1
    ring
  simp only [current, divergence, hN, flat_apply, ← Algebra.smul_def, smul_smul,
    ← Finset.sum_smul]
  congr 1
  simp only [Fin.sum_univ_four, Forces.eta_00, Forces.eta_01, Forces.eta_02, Forces.eta_03,
    Forces.eta_10, Forces.eta_11, Forces.eta_12, Forces.eta_13, Forces.eta_20, Forces.eta_21,
    Forces.eta_22, Forces.eta_23, Forces.eta_30, Forces.eta_31, Forces.eta_32, Forces.eta_33,
    Forces.candidate1, Forces.ksq, Forces.kdot, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
    Forces.sgn_3]
  ring

/-- **The flat limit conserves charge for the reason the file on forces found.** In flat
spacetime the current of one wave, contracted with the wave vector, is zero. The proof does
not use the curved identities. It uses `Forces.maxwell_unique`, which says that the pair
`(1, -1)` is the one choice of flat equation whose source is conserved. So the exact curved
law lands on the equation that the search in flat spacetime singled out. -/
theorem flat_current_conserved (δ₄ : Fin 4 → Derivation ℝ A A) (k a : Fin 4 → ℝ) (φ : A)
    (hφ : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ) :
    ∑ μ, (Forces.sgn μ * k μ)
      • current δ₄ 0 flat (fieldStrength δ₄ fun ν => a ν • φ) μ = 0 := by
  have h := (Forces.maxwell_unique 1 (-1)).mpr rfl k a
  calc ∑ μ, (Forces.sgn μ * k μ) • current δ₄ 0 flat (fieldStrength δ₄ fun ν => a ν • φ) μ
      = ∑ μ, (-(Forces.sgn μ * k μ * Forces.candidate1 1 (-1) k a μ)) • φ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [flat_current_eq_candidate δ₄ k a φ hφ μ, smul_smul, mul_neg]
    _ = (-(∑ μ, Forces.sgn μ * k μ * Forces.candidate1 1 (-1) k a μ)) • φ := by
        rw [← Finset.sum_smul, Finset.sum_neg_distrib]
    _ = 0 := by rw [h, neg_zero, zero_smul]

/-! ## Where the curvature enters -/

/-- The covariant derivative of a covector, as a table. Its entry `b`, `d` is the covariant
derivative of `P d` along `b`. -/
def gradCo (P : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  fun b d => nablaCo δ Γ b P d

/-- The entries of the covariant derivative of a covector. -/
theorem gradCo_apply (P : Fin n → A) (b d : Fin n) :
    gradCo δ Γ P b d = nablaCo δ Γ b P d := rfl

/-- The field of a potential is the antisymmetric part of its covariant derivative. -/
theorem fieldStrength_eq_gradCo (htf : TorsionFree Γ) (P : Fin n → A) :
    fieldStrength δ P = gradCo δ Γ P - (gradCo δ Γ P)ᵀ := by
  ext a b
  rw [fieldStrength_eq_covariant δ Γ htf P a b]
  rfl

/-- The second covariant derivative of a covector, written out. -/
theorem nablaLow_gradCo (P : Fin n → A) (e d b : Fin n) :
    nablaLow δ Γ e (gradCo δ Γ P) d b
      = δ e (δ d (P b)) - ∑ f, δ e ((Γ d) f b) * P f - ∑ f, (Γ d) f b * δ e (P f)
        - ∑ m, (Γ e) m d * gradCo δ Γ P m b - ∑ m, (Γ e) m b * δ d (P m)
        + ∑ f, (Γ d * Γ e) f b * P f := by
  have h1 : δ e (gradCo δ Γ P d b)
      = δ e (δ d (P b)) - ∑ f, δ e ((Γ d) f b) * P f - ∑ f, (Γ d) f b * δ e (P f) := by
    have pt : ∀ f, δ e ((Γ d) f b * P f)
        = δ e ((Γ d) f b) * P f + (Γ d) f b * δ e (P f) := by
      intro f
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [gradCo_apply, nablaCo, map_sub, map_sum]
    simp only [pt, Finset.sum_add_distrib]
    ring
  have h2 : ((Γ e)ᵀ * gradCo δ Γ P) d b = ∑ m, (Γ e) m d * gradCo δ Γ P m b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h3 : (gradCo δ Γ P * Γ e) d b
      = ∑ m, (Γ e) m b * δ d (P m) - ∑ f, (Γ d * Γ e) f b * P f := by
    simp only [Matrix.mul_apply, gradCo_apply, nablaCo, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [nablaLow, Matrix.sub_apply, dMat_apply]
  rw [h1, h2, h3]
  ring

/-- **Two covariant derivatives of a covector do not commute.** Their difference is the
Riemann tensor applied to the covector. This is exact, and it is how curvature enters the
equation for the potential. -/
theorem ricci_identity (hδ : Commuting δ) (htf : TorsionFree Γ) (P : Fin n → A)
    (e d b : Fin n) :
    nablaLow δ Γ e (gradCo δ Γ P) d b - nablaLow δ Γ d (gradCo δ Γ P) e b
      = -∑ m, (curvature δ Γ e d) m b * P m := by
  have hA4 : ∑ m, (Γ e) m d * gradCo δ Γ P m b = ∑ m, (Γ d) m e * gradCo δ Γ P m b :=
    Finset.sum_congr rfl fun m _ => by rw [htf e m d]
  have hC : ∑ m, (curvature δ Γ e d) m b * P m
      = ∑ f, δ e ((Γ d) f b) * P f - ∑ f, δ d ((Γ e) f b) * P f
        + ∑ f, (Γ e * Γ d) f b * P f - ∑ f, (Γ d * Γ e) f b * P f := by
    simp only [curvature, Matrix.add_apply, Matrix.sub_apply, dMat_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [nablaLow_gradCo, nablaLow_gradCo]
  linear_combination hδ e d (P b) - hA4 + hC

/-- With its second index raised, the curvature matrix of a metric connection is
antisymmetric. -/
theorem raised_curvature_antisymm (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (hc : Compatible δ Γ g) (c d : Fin n) :
    (curvature δ Γ c d * ginv)ᵀ = -(curvature δ Γ c d * ginv) := by
  have hinv' := inverse_left g ginv hinv
  have hs := inverse_symm g ginv hg hinv
  have hN := lowered_curvature_antisymm δ Γ g hδ hg hc c d
  have hX : curvature δ Γ c d * ginv = ginv * (g * curvature δ Γ c d) * ginv := by
    rw [← mul_assoc, hinv', one_mul]
  rw [hX, transpose_mul, transpose_mul, hN, hs]
  simp only [mul_neg, neg_mul, mul_assoc]

/-- The Ricci tensor applied to a covector, with one index raised by the inverse metric. -/
def ricciCo (P : Fin n → A) (d : Fin n) : A :=
  ∑ k, ∑ m, ricci δ Γ k d * ginv k m * P m

/-- The Ricci tensor of a metric connection is symmetric, so the Ricci term can be written
with either index of the Ricci tensor. -/
theorem ricciCo_symm (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A) (d : Fin n) :
    ricciCo δ Γ ginv P d = ∑ k, ∑ m, ricci δ Γ d k * ginv k m * P m := by
  rw [ricciCo]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [ricci_symm δ Γ g ginv hδ htf hg hinv hc k d]

/-- The wave operator on a covector: the covariant divergence of its covariant derivative. -/
def boxCo (P : Fin n → A) (d : Fin n) : A :=
  divergence δ Γ ginv (gradCo δ Γ P) d

/-- Swapping the order of two covariant derivatives inside a divergence costs one Ricci
term. -/
theorem divergence_gradCo_transpose (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A) (d : Fin n) :
    divergence δ Γ ginv (gradCo δ Γ P)ᵀ d
      = δ d (covDiv δ Γ ginv P) + ricciCo δ Γ ginv P d := by
  have h1 : ∀ b e, nablaLow δ Γ e (gradCo δ Γ P)ᵀ b d
      = nablaLow δ Γ d (gradCo δ Γ P)ᵀ b e - ∑ m, (curvature δ Γ e d) m b * P m := by
    intro b e
    have h := ricci_identity δ Γ hδ htf P e d b
    rw [nablaLow_transpose, nablaLow_transpose, Matrix.transpose_apply,
      Matrix.transpose_apply]
    linear_combination h
  have h2 : ∑ b, ∑ e, ginv b e * nablaLow δ Γ d (gradCo δ Γ P)ᵀ b e
      = δ d (covDiv δ Γ ginv P) := by
    rw [trace_nablaLow δ Γ g ginv hg hinv hc d]
    rfl
  have h3 : ∑ b, ∑ e, ginv b e * ∑ m, (curvature δ Γ e d) m b * P m
      = -ricciCo δ Γ ginv P d := by
    have hR : ∀ m, ∑ e, (curvature δ Γ e d * ginv) e m = ∑ k, ricci δ Γ k d * ginv k m := by
      intro m
      simp only [Matrix.mul_apply, ricci, Finset.sum_mul]
      exact Finset.sum_comm
    have hanti : ∀ m e, (curvature δ Γ e d * ginv) m e = -(curvature δ Γ e d * ginv) e m :=
      fun m e => entry_antisymm (raised_curvature_antisymm δ Γ g ginv hδ hg hinv hc e d) m e
    calc ∑ b, ∑ e, ginv b e * ∑ m, (curvature δ Γ e d) m b * P m
        = ∑ m, ∑ e, (curvature δ Γ e d * ginv) m e * P m := by
          simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
          calc ∑ b, ∑ e, ∑ m, ginv b e * ((curvature δ Γ e d) m b * P m)
              = ∑ e, ∑ b, ∑ m, ginv b e * ((curvature δ Γ e d) m b * P m) := Finset.sum_comm
            _ = ∑ e, ∑ m, ∑ b, ginv b e * ((curvature δ Γ e d) m b * P m) :=
                Finset.sum_congr rfl fun e _ => Finset.sum_comm
            _ = ∑ m, ∑ e, ∑ b, ginv b e * ((curvature δ Γ e d) m b * P m) := Finset.sum_comm
            _ = ∑ m, ∑ e, ∑ b, (curvature δ Γ e d) m b * ginv b e * P m :=
                Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ =>
                  Finset.sum_congr rfl fun b _ => by ring
      _ = -∑ m, ∑ e, (curvature δ Γ e d * ginv) e m * P m := by
          simp only [hanti, neg_mul, Finset.sum_neg_distrib]
      _ = -∑ m, ∑ k, ricci δ Γ k d * ginv k m * P m := by
          simp only [← Finset.sum_mul, hR]
      _ = -ricciCo δ Γ ginv P d := by
          rw [ricciCo, Finset.sum_comm]
  simp only [divergence, h1, mul_sub, Finset.sum_sub_distrib]
  rw [h2, h3]
  ring

/-- **Maxwell's equation for the potential, with the curvature term.** The current of the
field of a potential is the wave operator on the potential, minus the gradient of the
divergence of the potential, minus the Ricci tensor applied to the potential. Nothing is
dropped. -/
theorem current_commuted_form (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A) (d : Fin n) :
    current δ Γ ginv (fieldStrength δ P) d
      = boxCo δ Γ ginv P d - δ d (covDiv δ Γ ginv P) - ricciCo δ Γ ginv P d := by
  rw [current, fieldStrength_eq_gradCo δ Γ htf P, divergence_sub,
    divergence_gradCo_transpose δ Γ g ginv hδ htf hg hinv hc P d, boxCo]
  ring

/-! ## Gauge invariance picks the curvature term -/

/-- A family of equations with two derivatives for a potential in a curved spacetime, with
four free numbers: `a` times the wave operator, `b` times the gradient of the divergence, `c`
times the Ricci tensor applied to the potential, and `s` times the scalar curvature times the
potential. -/
noncomputable def curvedCandidate (a b c s : ℝ) (P : Fin n → A) (d : Fin n) : A :=
  a • boxCo δ Γ ginv P d + b • δ d (covDiv δ Γ ginv P) + c • ricciCo δ Γ ginv P d
    + s • (Curvature.scalar δ Γ ginv * P d)

/-- The covariant derivative of a sum of two covectors. -/
theorem nablaCo_add (e : Fin n) (P Q : Fin n → A) (a : Fin n) :
    nablaCo δ Γ e (P + Q) a = nablaCo δ Γ e P a + nablaCo δ Γ e Q a := by
  simp only [nablaCo, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  ring

/-- The same, for the whole table of covariant derivatives. -/
theorem gradCo_add (P Q : Fin n → A) :
    gradCo δ Γ (P + Q) = gradCo δ Γ P + gradCo δ Γ Q := by
  ext b d
  exact nablaCo_add δ Γ b P Q d

/-- The wave operator on a sum of two covectors. -/
theorem boxCo_add (P Q : Fin n → A) (d : Fin n) :
    boxCo δ Γ ginv (P + Q) d = boxCo δ Γ ginv P d + boxCo δ Γ ginv Q d := by
  rw [boxCo, gradCo_add, divergence_add]
  rfl

/-- The divergence of a sum of two covectors. -/
theorem covDiv_add (P Q : Fin n → A) :
    covDiv δ Γ ginv (P + Q) = covDiv δ Γ ginv P + covDiv δ Γ ginv Q := by
  simp only [covDiv, nablaCo_add, mul_add, Finset.sum_add_distrib]

/-- The Ricci term of a sum of two covectors. -/
theorem ricciCo_add (P Q : Fin n → A) (d : Fin n) :
    ricciCo δ Γ ginv (P + Q) d = ricciCo δ Γ ginv P d + ricciCo δ Γ ginv Q d := by
  simp only [ricciCo, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Every member of the family is additive in the potential. -/
theorem curvedCandidate_add (a b c s : ℝ) (P Q : Fin n → A) (d : Fin n) :
    curvedCandidate δ Γ ginv a b c s (P + Q) d
      = curvedCandidate δ Γ ginv a b c s P d + curvedCandidate δ Γ ginv a b c s Q d := by
  simp only [curvedCandidate, boxCo_add, covDiv_add, ricciCo_add, map_add, Pi.add_apply, mul_add,
    smul_add]
  abel

/-- The field of a gradient is zero. -/
theorem fieldStrength_grad (hδ : Commuting δ) (χ : A) : fieldStrength δ (grad δ χ) = 0 := by
  ext a b
  simp only [fieldStrength_apply, grad, Matrix.zero_apply]
  rw [hδ a b χ, sub_self]

/-- The zero field has no current. -/
theorem current_zero (d : Fin n) : current δ Γ ginv 0 d = 0 := by
  simp only [current, divergence, nablaLow, dMat_zero, mul_zero, zero_mul, sub_zero,
    Matrix.zero_apply, Finset.sum_const_zero]

/-- The wave operator on a gradient. Moving the gradient to the front costs one Ricci
term. -/
theorem boxCo_grad (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (χ : A) (d : Fin n) :
    boxCo δ Γ ginv (grad δ χ) d
      = δ d (covDiv δ Γ ginv (grad δ χ)) + ricciCo δ Γ ginv (grad δ χ) d := by
  have h := current_commuted_form δ Γ g ginv hδ htf hg hinv hc (grad δ χ) d
  rw [fieldStrength_grad δ hδ χ, current_zero] at h
  linear_combination -h

/-- A member of the family applied to a gradient. Three terms are left. -/
theorem curvedCandidate_grad (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (a b c s : ℝ) (χ : A) (d : Fin n) :
    curvedCandidate δ Γ ginv a b c s (grad δ χ) d
      = (a + b) • δ d (covDiv δ Γ ginv (grad δ χ))
        + (a + c) • ricciCo δ Γ ginv (grad δ χ) d
        + s • (Curvature.scalar δ Γ ginv * δ d χ) := by
  rw [curvedCandidate, boxCo_grad δ Γ g ginv hδ htf hg hinv hc χ d]
  simp only [grad]
  module

/-- **The exact gauge variation of the family.** Adding the gradient of a function `χ` to the
potential changes the equation by three terms. The first carries `a + b`, the second carries
`a + c`, and the third carries `s`. -/
theorem gauge_variation (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (a b c s : ℝ) (P : Fin n → A) (χ : A)
    (d : Fin n) :
    curvedCandidate δ Γ ginv a b c s (P + grad δ χ) d
      = curvedCandidate δ Γ ginv a b c s P d
        + (a + b) • δ d (covDiv δ Γ ginv (grad δ χ))
        + (a + c) • ricciCo δ Γ ginv (grad δ χ) d
        + s • (Curvature.scalar δ Γ ginv * δ d χ) := by
  rw [curvedCandidate_add, curvedCandidate_grad δ Γ g ginv hδ htf hg hinv hc]
  abel

/-- If a member of the family is gauge invariant in one geometry, the three terms of its gauge
variation add up to zero there, for every function. -/
theorem variation_zero_of_invariant (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (a b c s : ℝ)
    (H : ∀ (P : Fin n → A) (χ : A) (d : Fin n),
      curvedCandidate δ Γ ginv a b c s (P + grad δ χ) d = curvedCandidate δ Γ ginv a b c s P d)
    (χ : A) (d : Fin n) :
    (a + b) • δ d (covDiv δ Γ ginv (grad δ χ)) + (a + c) • ricciCo δ Γ ginv (grad δ χ) d
      + s • (Curvature.scalar δ Γ ginv * δ d χ) = 0 := by
  have h := H 0 χ d
  rw [gauge_variation δ Γ g ginv hδ htf hg hinv hc] at h
  linear_combination h

/-- **The gauge invariant equation, in every geometry.** With `b = -a`, `c = -a` and `s = 0`
the equation of the family does not change when a gradient is added to the potential. The
Ricci term comes with the same weight as the gradient of the divergence, and the scalar
curvature term is absent. -/
theorem curvedCandidate_gauge_invariant (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (a : ℝ) (P : Fin n → A) (χ : A)
    (d : Fin n) :
    curvedCandidate δ Γ ginv a (-a) (-a) 0 (P + grad δ χ) d
      = curvedCandidate δ Γ ginv a (-a) (-a) 0 P d := by
  rw [gauge_variation δ Γ g ginv hδ htf hg hinv hc]
  simp only [add_neg_cancel, zero_smul, add_zero]

/-- **The gauge invariant equation is Maxwell's.** The current of the field of a potential is
the member of the family with `a = 1`, `b = -1`, `c = -1`, `s = 0`. -/
theorem current_eq_curvedCandidate (hδ : Commuting δ) (htf : TorsionFree Γ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (hc : Compatible δ Γ g) (P : Fin n → A) (d : Fin n) :
    current δ Γ ginv (fieldStrength δ P) d = curvedCandidate δ Γ ginv 1 (-1) (-1) 0 P d := by
  rw [current_commuted_form δ Γ g ginv hδ htf hg hinv hc, curvedCandidate]
  simp only [one_smul, neg_smul, zero_smul, add_zero]
  ring

/-! ## Flat space, where the curvature terms drop out -/

/-- The zero connection is compatible with the identity matrix as a metric. -/
theorem zero_compatible_one : Compatible δ 0 (1 : Matrix (Fin n) (Fin n) A) := by
  intro c
  rw [dMat_one]
  simp

/-- The zero connection has no curvature. -/
theorem curvature_zero_connection (c d : Fin n) :
    curvature δ (0 : Fin n → Matrix (Fin n) (Fin n) A) c d = 0 := by
  simp [curvature, dMat_zero]

/-- The zero connection has no Ricci tensor. -/
theorem ricci_zero_connection : ricci δ (0 : Fin n → Matrix (Fin n) (Fin n) A) = 0 := by
  ext b d
  simp [ricci, curvature_zero_connection]

/-- For the zero connection the Ricci term of the potential is zero. -/
theorem ricciCo_zero_connection (P : Fin n → A) (d : Fin n) :
    ricciCo δ (0 : Fin n → Matrix (Fin n) (Fin n) A) ginv P d = 0 := by
  simp [ricciCo, ricci_zero_connection]

/-- The zero connection has no scalar curvature. -/
theorem scalar_zero_connection :
    Curvature.scalar δ (0 : Fin n → Matrix (Fin n) (Fin n) A) ginv = 0 := by
  simp [Curvature.scalar, ricci_zero_connection]

/-- **The family of equations in flat spacetime.** Take flat spacetime, with the zero
connection, and a potential that is a constant pattern `a` times one wave `φ` with wave
vector `k`. Then the family of this file is minus the family `candidate1` of the file on
forces, times the wave, and the two curvature terms drop out. -/
theorem flat_curvedCandidate_eq_candidate1 (δ₄ : Fin 4 → Derivation ℝ A A) (α β c s : ℝ)
    (k a : Fin 4 → ℝ) (φ : A) (hφ : ∀ μ ν, δ₄ μ (δ₄ ν φ) = (-(k μ * k ν)) • φ) (d : Fin 4) :
    curvedCandidate δ₄ 0 flat α β c s (fun μ => a μ • φ) d
      = (-Forces.candidate1 α β k a d) • φ := by
  have hG : ∀ b m, gradCo δ₄ 0 (fun μ => a μ • φ) b m = a m • δ₄ b φ := by
    intro b m
    simp only [gradCo_apply, nablaCo, Pi.zero_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, Derivation.map_smul]
  have hN : ∀ e b, nablaLow δ₄ 0 e (gradCo δ₄ 0 fun μ => a μ • φ) b d
      = (-(a d * (k e * k b))) • φ := by
    intro e b
    simp only [nablaLow, Pi.zero_apply, transpose_zero, zero_mul, mul_zero, sub_zero,
      dMat_apply, hG, Derivation.map_smul, hφ, smul_smul]
    congr 1
    ring
  have hbox : boxCo δ₄ 0 flat (fun μ => a μ • φ) d = (-(Forces.ksq k * a d)) • φ := by
    simp only [boxCo, divergence, hN, flat_apply, ← Algebra.smul_def, smul_smul,
      ← Finset.sum_smul]
    congr 1
    simp only [Fin.sum_univ_four, Forces.eta_00, Forces.eta_01, Forces.eta_02, Forces.eta_03,
      Forces.eta_10, Forces.eta_11, Forces.eta_12, Forces.eta_13, Forces.eta_20,
      Forces.eta_21, Forces.eta_22, Forces.eta_23, Forces.eta_30, Forces.eta_31,
      Forces.eta_32, Forces.eta_33, Forces.ksq, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
      Forces.sgn_3]
    ring
  have hdiv : δ₄ d (covDiv δ₄ 0 flat fun μ => a μ • φ)
      = (-(k d * Forces.kdot k a)) • φ := by
    simp only [covDiv, nablaCo, Pi.zero_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, Derivation.map_smul, flat_apply, ← Algebra.smul_def,
      smul_smul, map_sum, hφ, ← Finset.sum_smul]
    congr 1
    simp only [Fin.sum_univ_four, Forces.eta_00, Forces.eta_01, Forces.eta_02, Forces.eta_03,
      Forces.eta_10, Forces.eta_11, Forces.eta_12, Forces.eta_13, Forces.eta_20,
      Forces.eta_21, Forces.eta_22, Forces.eta_23, Forces.eta_30, Forces.eta_31,
      Forces.eta_32, Forces.eta_33, Forces.kdot, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
      Forces.sgn_3]
    ring
  rw [curvedCandidate, hbox, hdiv, ricciCo_zero_connection, scalar_zero_connection, zero_mul]
  simp only [Forces.candidate1]
  module

/-! ## The theorems are not empty -/

section Examples

open MvPolynomial

/-- A potential on the curved example of the file on curvature. -/
noncomputable def hypPotential : Fin 2 → MvPolynomial (Fin 2) ℝ := ![0, X 0 ^ 2]

/-- The field of the example potential. -/
theorem hyp_field : fieldStrength planeD hypPotential = !![0, 2 * X 0; -(2 * X 0), 0] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [fieldStrength, hypPotential, planeD, Derivation.leibniz_pow]

/-- The current of the example field. -/
theorem hyp_current :
    current planeD hypConnection hypInverse (fieldStrength planeD hypPotential)
      = ![2 * X 0, 2 + 2 * X 0 ^ 2] := by
  have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    intro i
    rw [← map_ofNat (algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) 2]
    exact Derivation.map_algebraMap _ _
  funext d
  rw [hyp_field]
  fin_cases d <;>
    simp [current, divergence, nablaLow, planeD, hypConnection, hypInverse, Matrix.mul_apply,
      Fin.sum_univ_two, h2] <;> ring

/-- **The equations have content on a curved space.** On the curved example of the file on
curvature there is a potential whose field is not zero and whose current is not zero. So the
identities of this file are not statements about the zero field alone. -/
theorem curved_example_has_current :
    fieldStrength planeD hypPotential ≠ 0 ∧
      current planeD hypConnection hypInverse (fieldStrength planeD hypPotential) ≠ 0 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    rw [hyp_field] at h1
    have h2 := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : ℝ)) h1
    simp at h2
  · intro h
    have h1 := congrFun h 1
    rw [hyp_current] at h1
    have h2 := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : ℝ)) h1
    norm_num at h2

/-- Charge conservation on the curved example, as an instance of the general theorem. -/
theorem curved_example_charge_conservation :
    covDiv planeD hypConnection hypInverse
      (current planeD hypConnection hypInverse (fieldStrength planeD hypPotential)) = 0 :=
  charge_conservation planeD hypConnection hypMetric hypInverse planeD_commuting
    hypConnection_torsion_free hypMetric_symm hypMetric_inverse hypConnection_compatible _
    (fieldStrength_antisymm planeD hypPotential)

/-! ### The gauge invariant equation is the only one -/

/-- The coordinate derivative on polynomials in one variable. -/
noncomputable def lineD :
    Fin 1 → Derivation ℝ (MvPolynomial (Fin 1) ℝ) (MvPolynomial (Fin 1) ℝ) :=
  fun i => pderiv i

/-- The derivative on the line commutes with itself. -/
theorem lineD_commuting : Commuting lineD := polynomial_derivatives_commute 1

/-- On the flat line, the first term of the gauge variation is not zero. For the cube of the
coordinate it is `6`. -/
theorem line_value :
    lineD 0 (covDiv lineD 0 1 (grad lineD (X 0 * X 0 * X 0))) = 6 := by
  simp [covDiv, nablaCo, grad, lineD]
  ring

/-- The three coordinate derivatives on polynomials in three variables. -/
noncomputable def spaceD :
    Fin 3 → Derivation ℝ (MvPolynomial (Fin 3) ℝ) (MvPolynomial (Fin 3) ℝ) :=
  fun i => pderiv i

/-- A curved metric in three dimensions with polynomial entries: the curved plane of the
file on curvature, times a straight line. -/
noncomputable def slabMetric : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  !![1, X 0, 0; X 0, 1 + X 0 ^ 2, 0; 0, 0, 1]

/-- The inverse of `slabMetric`. -/
noncomputable def slabInverse : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  !![1 + X 0 ^ 2, -X 0, 0; -X 0, 1, 0; 0, 0, 1]

/-- The connection of `slabMetric`, written out. -/
noncomputable def slabConnection :
    Fin 3 → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  ![!![-X 0, -X 0 ^ 2, 0; 1, X 0, 0; 0, 0, 0],
    !![-X 0 ^ 2, -X 0 - X 0 ^ 3, 0; X 0, X 0 ^ 2, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0]]

/-- The three coordinate derivatives commute. -/
theorem spaceD_commuting : Commuting spaceD := polynomial_derivatives_commute 3

/-- The metric of the example in three dimensions is symmetric. -/
theorem slabMetric_symm : slabMetricᵀ = slabMetric := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [slabMetric]

/-- `slabInverse` is the inverse of `slabMetric`. -/
theorem slabMetric_inverse : slabMetric * slabInverse = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [slabMetric, slabInverse, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The connection of the example in three dimensions is torsion free. -/
theorem slabConnection_torsion_free : TorsionFree slabConnection := by
  intro c a b
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [slabConnection]

/-- The connection of the example in three dimensions is compatible with its metric. -/
theorem slabConnection_compatible : Compatible spaceD slabConnection slabMetric := by
  intro c
  refine Matrix.ext fun a b => ?_
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [spaceD, slabConnection, slabMetric, Matrix.mul_apply, Fin.sum_univ_three,
      Derivation.leibniz_pow] <;> ring

/-- The Ricci tensor of the example in three dimensions. -/
theorem slab_ricci :
    ricci spaceD slabConnection = !![-1, -X 0, 0; -X 0, -1 - X 0 ^ 2, 0; 0, 0, 0] := by
  refine Matrix.ext fun b d => ?_
  fin_cases b <;> fin_cases d <;>
    simp [ricci, curvature, spaceD, slabConnection, Matrix.mul_apply, Fin.sum_univ_three,
      Derivation.leibniz_pow] <;> ring

/-- The scalar curvature of the example in three dimensions. -/
theorem slab_scalar : Curvature.scalar spaceD slabConnection slabInverse = -2 := by
  simp only [Curvature.scalar, slab_ricci, Fin.sum_univ_three]
  simp [slabInverse]
  ring

/-- On the example in three dimensions, along the straight direction, the first two terms of
the gauge variation are zero. -/
theorem slab_values_straight :
    covDiv spaceD slabConnection slabInverse (grad spaceD (X 2)) = 0 ∧
      ricciCo spaceD slabConnection slabInverse (grad spaceD (X 2)) 2 = 0 ∧
      spaceD 2 (X 2 : MvPolynomial (Fin 3) ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [covDiv, nablaCo, grad, spaceD, slabConnection, slabInverse, Fin.sum_univ_three]
  · simp [ricciCo, slab_ricci, grad, spaceD, slabInverse, Fin.sum_univ_three]
  · simp [spaceD]

/-- On the example in three dimensions, along a curved direction, the three terms of the
gauge variation are `2`, `-1` and `-2`. -/
theorem slab_values_curved :
    spaceD 0 (covDiv spaceD slabConnection slabInverse (grad spaceD (X 0))) = 2 ∧
      ricciCo spaceD slabConnection slabInverse (grad spaceD (X 0)) 0 = -1 ∧
      spaceD 0 (X 0 : MvPolynomial (Fin 3) ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : covDiv spaceD slabConnection slabInverse (grad spaceD (X 0)) = X 0 + X 0 := by
      simp [covDiv, nablaCo, grad, spaceD, slabConnection, slabInverse, Fin.sum_univ_three]
      ring
    rw [h]
    simp [spaceD]
    norm_num
  · simp [ricciCo, slab_ricci, grad, spaceD, slabInverse, Fin.sum_univ_three]
    ring
  · simp [spaceD]

/-- **In the family, Maxwell's equation is the only gauge invariant one.** A member of the
family with four numbers is unchanged by every change of gauge, in every geometry of the kind
this file treats, exactly when `b = -a`, `c = -a` and `s = 0`. Two geometries are enough to
force this: the flat line, and a curved space of three dimensions. -/
theorem curved_maxwell_unique (a b c s : ℝ) :
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (n : ℕ) (δ : Fin n → Derivation ℝ A A)
        (Γ : Fin n → Matrix (Fin n) (Fin n) A) (g ginv : Matrix (Fin n) (Fin n) A),
        Commuting δ → TorsionFree Γ → gᵀ = g → g * ginv = 1 → Compatible δ Γ g →
        ∀ (P : Fin n → A) (χ : A) (d : Fin n),
          curvedCandidate δ Γ ginv a b c s (P + grad δ χ) d = curvedCandidate δ Γ ginv a b c s P d)
      ↔ b = -a ∧ c = -a ∧ s = 0 := by
  constructor
  · intro H
    have h1 := variation_zero_of_invariant lineD 0 1 1 lineD_commuting zero_torsion_free
      transpose_one (one_mul 1) (zero_compatible_one lineD) a b c s
      (H _ 1 lineD 0 1 1 lineD_commuting zero_torsion_free transpose_one (one_mul 1)
        (zero_compatible_one lineD)) (X 0 * X 0 * X 0) 0
    rw [line_value, ricciCo_zero_connection, scalar_zero_connection] at h1
    have hs := H _ 3 spaceD slabConnection slabMetric slabInverse spaceD_commuting
      slabConnection_torsion_free slabMetric_symm slabMetric_inverse slabConnection_compatible
    have h2 := variation_zero_of_invariant spaceD slabConnection slabMetric slabInverse
      spaceD_commuting slabConnection_torsion_free slabMetric_symm slabMetric_inverse
      slabConnection_compatible a b c s hs (X 2) 2
    rw [slab_values_straight.1, slab_values_straight.2.1, slab_values_straight.2.2,
      slab_scalar] at h2
    have h3 := variation_zero_of_invariant spaceD slabConnection slabMetric slabInverse
      spaceD_commuting slabConnection_torsion_free slabMetric_symm slabMetric_inverse
      slabConnection_compatible a b c s hs (X 0) 0
    rw [slab_values_curved.1, slab_values_curved.2.1, slab_values_curved.2.2,
      slab_scalar] at h3
    have e1 := congrArg (MvPolynomial.eval fun _ : Fin 1 => (0 : ℝ)) h1
    have e2 := congrArg (MvPolynomial.eval fun _ : Fin 3 => (0 : ℝ)) h2
    have e3 := congrArg (MvPolynomial.eval fun _ : Fin 3 => (0 : ℝ)) h3
    simp only [map_add, map_zero, map_neg, map_one, map_ofNat, MvPolynomial.smul_eval,
      mul_zero, zero_mul, add_zero, mul_one] at e1 e2 e3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ A _ _ n δ Γ g ginv hδ htf hg hinv hc P χ d
    exact curvedCandidate_gauge_invariant δ Γ g ginv hδ htf hg hinv hc a P χ d

end Examples

/-! ## Any metric, with its own connection -/

/-- **Charge conservation for any metric.** Take a symmetric metric with an inverse and use
its own connection, given by Christoffel's formula. Nothing else is assumed. -/
theorem charge_conservation_of_metric (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (F : Matrix (Fin n) (Fin n) A) (hF : Fᵀ = -F) :
    covDiv δ (leviCivita δ g ginv) ginv (current δ (leviCivita δ g ginv) ginv F) = 0 :=
  charge_conservation δ (leviCivita δ g ginv) g ginv hδ (leviCivita_torsion_free δ g ginv hg)
    hg hinv (leviCivita_compatible δ g ginv hg hinv) F hF

/-- **The balance of energy and momentum for any metric.** The field is the field of a
potential, and the connection is the one that Christoffel's formula gives. -/
theorem stress_divergence_of_metric (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (P : Fin n → A) (b : Fin n) :
    divergence δ (leviCivita δ g ginv) ginv (stress g ginv (fieldStrength δ P)) b
      = ∑ c, ∑ d, current δ (leviCivita δ g ginv) ginv (fieldStrength δ P) c * ginv c d
          * fieldStrength δ P b d :=
  stress_divergence_of_potential δ (leviCivita δ g ginv) g ginv hδ
    (leviCivita_torsion_free δ g ginv hg) hg hinv (leviCivita_compatible δ g ginv hg hinv) P b

/-- **Maxwell's equation for the potential, for any metric.** The connection is the one that
Christoffel's formula gives, and the curvature term is the Ricci tensor of the metric. -/
theorem current_commuted_form_of_metric (hδ : Commuting δ) (hg : gᵀ = g)
    (hinv : g * ginv = 1) (P : Fin n → A) (d : Fin n) :
    current δ (leviCivita δ g ginv) ginv (fieldStrength δ P) d
      = boxCo δ (leviCivita δ g ginv) ginv P d
        - δ d (covDiv δ (leviCivita δ g ginv) ginv P)
        - ricciCo δ (leviCivita δ g ginv) ginv P d :=
  current_commuted_form δ (leviCivita δ g ginv) g ginv hδ
    (leviCivita_torsion_free δ g ginv hg) hg hinv (leviCivita_compatible δ g ginv hg hinv) P d

/-- **Einstein's equation and Maxwell's equations together, for any metric.** The field is
the field of a potential, and the connection is the one that Christoffel's formula gives. -/
theorem lorentz_force_of_metric (hδ : Commuting δ) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (P : Fin n → A) (Λ : A) (hΛ : ∀ e, δ e Λ = 0) (κ : ℝ) (hκ : κ ≠ 0)
    (M : Matrix (Fin n) (Fin n) A)
    (h : einstein δ (leviCivita δ g ginv) g ginv + Λ • g
      = κ • (stress g ginv (fieldStrength δ P) + M)) (b : Fin n) :
    divergence δ (leviCivita δ g ginv) ginv M b
      = -∑ c, ∑ d, current δ (leviCivita δ g ginv) ginv (fieldStrength δ P) c * ginv c d
          * fieldStrength δ P b d :=
  lorentz_force_of_potential δ (leviCivita δ g ginv) g ginv hδ
    (leviCivita_torsion_free δ g ginv hg) hg hinv (leviCivita_compatible δ g ginv hg hinv) P
    Λ hΛ κ hκ M h b

/-! ## Smooth fields -/

section Smooth

/-- **Charge conservation for smooth fields on a smooth curved spacetime.** Take any
symmetric matrix of smooth functions on `ℝⁿ` that has an inverse with smooth entries, with the
connection that Christoffel's formula gives, and any antisymmetric matrix of smooth functions
as the field. Then the divergence of the current of the field is zero at every point. -/
theorem smooth_charge_conservation (g ginv F : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (hF : Fᵀ = -F) :
    covDiv (smoothD n) (leviCivita (smoothD n) g ginv) ginv
      (current (smoothD n) (leviCivita (smoothD n) g ginv) ginv F) = 0 :=
  charge_conservation (smoothD n) (leviCivita (smoothD n) g ginv) g ginv (smoothD_commuting n)
    (leviCivita_torsion_free (smoothD n) g ginv hg) hg hinv
    (leviCivita_compatible (smoothD n) g ginv hg hinv) F hF

/-- **The homogeneous equations for a smooth potential on a smooth curved spacetime.** The
covariant derivatives of its field, summed over the three cyclic orders, cancel at every
point. -/
theorem smooth_homogeneous_maxwell (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (P : Fin n → SmoothFn n) (a b c : Fin n) :
    nablaLow (smoothD n) (leviCivita (smoothD n) g ginv) a (fieldStrength (smoothD n) P) b c
      + nablaLow (smoothD n) (leviCivita (smoothD n) g ginv) b (fieldStrength (smoothD n) P) c a
      + nablaLow (smoothD n) (leviCivita (smoothD n) g ginv) c (fieldStrength (smoothD n) P) a b
      = 0 :=
  homogeneous_maxwell_covariant (smoothD n) (leviCivita (smoothD n) g ginv)
    (smoothD_commuting n) (leviCivita_torsion_free (smoothD n) g ginv hg) P a b c

/-- **The balance of energy and momentum for a smooth potential on a smooth curved
spacetime.** The divergence of the energy and momentum of its field equals the current
contracted with the field, at every point. -/
theorem smooth_stress_divergence (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (P : Fin n → SmoothFn n) (b : Fin n) :
    divergence (smoothD n) (leviCivita (smoothD n) g ginv) ginv
        (stress g ginv (fieldStrength (smoothD n) P)) b
      = ∑ c, ∑ d, current (smoothD n) (leviCivita (smoothD n) g ginv) ginv
          (fieldStrength (smoothD n) P) c * ginv c d * fieldStrength (smoothD n) P b d :=
  stress_divergence_of_potential (smoothD n) (leviCivita (smoothD n) g ginv) g ginv
    (smoothD_commuting n) (leviCivita_torsion_free (smoothD n) g ginv hg) hg hinv
    (leviCivita_compatible (smoothD n) g ginv hg hinv) P b

/-- **Maxwell's equation for a smooth potential on a smooth curved spacetime, with the
curvature term.** The current of the field is the wave operator on the potential, minus the
gradient of its divergence, minus the Ricci tensor applied to it. -/
theorem smooth_current_commuted_form (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))
    (hg : gᵀ = g) (hinv : g * ginv = 1) (P : Fin n → SmoothFn n) (d : Fin n) :
    current (smoothD n) (leviCivita (smoothD n) g ginv) ginv (fieldStrength (smoothD n) P) d
      = boxCo (smoothD n) (leviCivita (smoothD n) g ginv) ginv P d
        - smoothD n d (covDiv (smoothD n) (leviCivita (smoothD n) g ginv) ginv P)
        - ricciCo (smoothD n) (leviCivita (smoothD n) g ginv) ginv P d :=
  current_commuted_form (smoothD n) (leviCivita (smoothD n) g ginv) g ginv (smoothD_commuting n)
    (leviCivita_torsion_free (smoothD n) g ginv hg) hg hinv
    (leviCivita_compatible (smoothD n) g ginv hg hinv) P d

end Smooth

end Theory.Maxwell
