import CheckGasExchange

/-!
# Locality of the normalized Wilson insertion with the density factors retained

This is pointwise for the same history on both sides. Agreement for
the regular stencil is separate from agreement out to the chosen radius.
The loss from the two gas denominators occurs only in the forced term.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

def gas (R : Rep G c) (U : Config G c) := R.activities.gas R.p U

def quotient (P : Coefficient F c) (o : Site c) (D : SectionData F)
    (R : Rep G c) (U : Config G c) := P.density o D R U / (R.eval U : ℂ)

theorem gas_pos (h : 0 < R.eval U) : 0 < gas R U :=
  pos_of_mul_pos_right h (exp_pos _).le

theorem gas_le_one (h : R.activities.KBound R.p w) (a : w ≤ 1) (U : Config G c) :
    gas R U ≤ 1 := by
  obtain ⟨s,r⟩ := gas_bound h a U
  exact (le_abs_self _).trans ((norm_tsum_le_tsum_norm s).trans r)

theorem quotient_eq (h : 0 < R.eval U) (P : Coefficient F c) (o : Site c) (D : SectionData F) :
    quotient P o D R U = P.exponentialEntry o D R U + (∑' b, P.marked R b U) / (gas R U : ℂ) := by
  have y : (R.eval U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have z : (gas R U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gas_pos h).ne'
  rw [quotient,div_eq_iff y,Coefficient.density,Rep.eval,Complex.ofReal_mul]
  change _ = _ * ((exp (R.exponent U) : ℂ) * (gas R U : ℂ))
  field_simp
  rw [mul_comm (P.exponentialEntry ..)]
  rfl

theorem quotient_bound (D : SectionData F) (i : 0 < R.eval U) (j : 0 < R.eval V)
    (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (f : R.activities.ForcedFamily R.p) (s : P.Format o A R) (r : P.remBound o R κ B)
    (l : Agrees (inspected (D.footprint o)) U V) (e : Agrees (around o R.p.B n) U V) :
    ‖quotient P o D R U - quotient P o D R V‖ ≤
      2 * exp (-R.p.supportExponent*n) * B * (1 + κ/(gas R U * gas R V)) := by
  have p := gas_pos i
  have q := gas_pos j
  rw [quotient_eq i,quotient_eq j,add_sub_add_comm,div_sub_div _ _
    (Complex.ofReal_ne_zero.mpr p.ne') (Complex.ofReal_ne_zero.mpr q.ne')]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg q.le]
  have u := marked_exchange h a f s r e
  apply (add_le_add (regular_tail D s r l e)
    (div_le_div_of_nonneg_right u (mul_pos p q).le)).trans
  exact le_of_eq (by ring)

theorem quotient_healthy (D : SectionData F) (i : 0 < R.eval U) (j : 0 < R.eval V)
    (s : P.Format o A R) (r : P.remBound o R κ B)
    (l : Agrees (inspected (D.footprint o)) U V) (e : Agrees (around o R.p.B n) U V)
    (p : flags R.p.threshold U = ∅) (q : flags R.p.threshold V = ∅) :
    ‖quotient P o D R U - quotient P o D R V‖ ≤ 2 * exp (-R.p.supportExponent*n) * B := by
  rw [quotient_eq i,quotient_eq j,marked_empty _ _ p,marked_empty _ _ q,
    zero_div,zero_div,add_zero,add_zero]
  exact regular_tail D s r l e

theorem quotient_weighted (D : SectionData F) (i : 0 < R.eval U) (j : 0 < R.eval V)
    (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (f : R.activities.ForcedFamily R.p) (s : P.Format o A R) (r : P.remBound o R κ B)
    (l : Agrees (inspected (D.footprint o)) U V) (e : Agrees (around o R.p.B n) U V) :
    gas R U * gas R V * ‖quotient P o D R U - quotient P o D R V‖ ≤
      2 * exp (-R.p.supportExponent*n) * B * (1 + κ) := by
  have p := mul_pos (gas_pos i) (gas_pos j)
  have q := (mul_le_of_le_one_left (gas_pos j).le (gas_le_one h a U)).trans (gas_le_one h a V)
  have y := quotient_bound D i j h a f s r l e
  obtain ⟨b,z,g,u,v,_⟩ := r
  have b' : 0 ≤ B := by linarith
  apply (mul_le_mul_of_nonneg_left y p.le).trans
  rw [mul_left_comm, mul_add, mul_one, mul_div_cancel₀ _ p.ne']
  exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.gas_pos
#print axioms WilsonPublicCheck.Blocking.gas_le_one
#print axioms WilsonPublicCheck.Blocking.quotient_eq
#print axioms WilsonPublicCheck.Blocking.quotient_bound
#print axioms WilsonPublicCheck.Blocking.quotient_healthy
#print axioms WilsonPublicCheck.Blocking.quotient_weighted
