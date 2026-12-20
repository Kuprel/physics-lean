import math.NormalTraces
import math.FockSlice
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite Taylor formula for one Fock coordinate

The substitution Xᵢ ↦ z is a normally ordered differential operator
on each polynomial of coordinate degree at most d. The cutoff is
explicit and the value is independent of all higher cutoffs.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open FockSlice MvPolynomial Finset

variable {ι : Type} (i : ι)

theorem jets_power (k b : ℕ) {p : Poly ι} (hp : pderiv i p = 0) :
    jets i b (X i^k * p) = (k.descFactorial b : Poly ι) * (X i^(k-b) * p) := by
  induction b with
  | zero => simp [jets]
  | succ b ih =>
    have e : pderiv i (↑(k.descFactorial b) : Poly ι) = 0 := by
      rw [← map_natCast (C : ℂ →+* Poly ι), pderiv_C]
    rw [jets_step, ih, pderiv_mul, e, zero_mul, zero_add, pderiv_mul, hp, mul_zero,
      add_zero, pderiv_pow, pderiv_X_self, mul_one, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.sub_sub]
    ring

theorem choose_factor (k b : ℕ) :
    C ((b.factorial:ℂ)⁻¹) * (k.descFactorial b : Poly ι) = (k.choose b : Poly ι) := by
  rw [← map_natCast (C : ℂ →+* Poly ι), ← map_mul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)), map_natCast]

def taylor (z : ℂ) (d : ℕ) (p : Poly ι) :=
  ∑ b ∈ range (d+1), ((b.factorial:ℂ)⁻¹) • ((C z-X i)^b * jets i b p)

theorem taylor_power (z : ℂ) {d k : ℕ} (hk : k ≤ d)
    {p : Poly ι} (hp : pderiv i p = 0) :
    taylor i z d (X i^k * p) = C z ^ k * p := by
  have e (b : ℕ) :
      ((b.factorial:ℂ)⁻¹) • ((C z-X i)^b * jets i b (X i^k * p)) =
        ((C z-X i)^b * X i^(k-b) * (k.choose b: Poly ι)) * p := by
    rw [jets_power _ _ _ hp, MvPolynomial.smul_eq_C_mul, ← choose_factor]
    ring
  have h := add_pow (C z - (X i : Poly ι)) (X i) k
  rw [sub_add_cancel] at h
  simp only [taylor, e, h, sum_mul]
  symm
  apply Finset.sum_subset (range_mono (Nat.succ_le_succ hk))
  intro b _ hb
  rw [mem_range, not_lt] at hb
  rw [Nat.choose_eq_zero_of_lt hb, Nat.cast_zero, mul_zero, zero_mul]

variable [DecidableEq ι]

theorem taylor_slice (z : ℂ) {d : ℕ} {p : Poly ι} (hp : p.degreeOf i ≤ d) :
    taylor i z d p = slice i z p := by
  have expand (s : ι →₀ ℕ) (c : ℂ) (hs : s i ≤ d) :
      taylor i z d (monomial s c) = slice i z (monomial s c) := by
    have h : pderiv i (monomial (s.erase i) c) = 0 := by simp [pderiv_monomial]
    rw [slice_monomial, front i s, taylor_power _ _ hs h, MvPolynomial.smul_eq_C_mul, map_pow]
  rw [p.as_sum, taylor, map_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s hs => expand s _ ((monomial_le_degreeOf _ hs).trans hp)

end
end Theory.MatrixOscillator
