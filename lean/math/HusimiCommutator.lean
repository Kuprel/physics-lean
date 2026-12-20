import math.HusimiTranslation
import math.HusimiForm

/-!
# The center commutator of a plane measurement

Use integration by parts on the actual plane density. A linear
combination of two real identities isolates the complex derivative.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open QuantumField MatrixOscillator.Slater MeasureTheory Complex
open scoped ComplexConjugate

structure Derivatives (f g h : ℂ → ℂ) : Prop where
  value : Test f
  first : Test g
  second : Test h
  line : ∀ v z, HasLineDerivAt ℝ f (v * g z + conj v * h z) z v

variable {n : ℕ} {f g h : ℂ → ℂ}

theorem direction_pair (e : Test f) (p q : Fock (Fin n)) (v : ℂ) :
    (Real.pi:ℂ)⁻¹ * (∫ z, f z * direction p q v z) =
      v * (form f p (down n 1 q) - form f (power n 1 * p) q) +
      conj v * (form f (down n 1 p) q - form f p (power n 1 * q)) := by
  have t (a b : Fock (Fin n)) := e.mul_integrable (symbol_integrable a b)
  have r (a b c d : Fock (Fin n)) (w : ℂ) :
      Integrable (fun z => w * (f z * symbol a b z) - w * (f z * symbol c d z)) :=
    ((t a b).const_mul w).sub ((t c d).const_mul w)
  simp only [form,direction,mul_add,mul_left_comm (f _) v,mul_left_comm (f _) (conj v),
    mul_sub]
  rw [integral_add (r p (down n 1 q) (power n 1 * p) q v)
    (r (down n 1 p) q p (power n 1 * q) (conj v)),
    integral_sub ((t _ _).const_mul _) ((t _ _).const_mul _),
    integral_sub ((t _ _).const_mul _) ((t _ _).const_mul _)]
  simp only [integral_const_mul]
  ring

theorem Derivatives.by_parts (e : Derivatives f g h) (p q : Fock (Fin n)) (v : ℂ) :
    v * (form f p (down n 1 q) - form f (power n 1 * p) q) +
      conj v * (form f (down n 1 p) q - form f p (power n 1 * q)) =
    -(v * form g p q + conj v * form h p q) := by
  have t := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (g := symbol p q) (v := v)
    (f' := fun z => v*g z + conj v*h z) (g' := direction p q v)
    ((e.first.combine e.second v (conj v)).mul_integrable (symbol_integrable p q))
    (e.value.mul_integrable (direction_integrable p q v))
    (e.value.mul_integrable (symbol_integrable p q))
    (fun z _ => e.line v z) (fun z _ => symbol_direction p q v z)
  rw [← direction_pair e.value,← form_combine e.first e.second]
  change (∫ z, f z * direction p q v z) =
    -∫ z, (v*g z + conj v*h z) * symbol p q z at t
  rw [t,mul_neg,form]

theorem Derivatives.commute (e : Derivatives f g h) (p q : Fock (Fin n)) :
    form f (power n 1 * p) q = form f p (down n 1 q) + form g p q := by
  have u := e.by_parts p q 1
  have v := e.by_parts p q I
  rw [map_one] at u
  rw [conj_I] at v
  apply mul_left_cancel₀ I_ne_zero
  linear_combination -I/2 * u - 1/2 * v

theorem Derivatives.centered (e : Derivatives f g h) (p q : Fock (Fin n))
    (z : down n 1 q = 0) : form f (power n 1 * p) q = form g p q := by
  rw [e.commute,z]
  simp [form,symbol,FockSlice.atPoint]

end
end Theory.Husimi
