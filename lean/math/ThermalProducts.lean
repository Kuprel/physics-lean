import math.ThermalEta

/-!
# Fermion occupations on a circle

A basis state is a finite subset of allowed positive modes. Half-integer
modes have vacuum shift −1/48. The periodic sector has shift 1/24.
The parity insertion in the antiperiodic sector has sign (−1)^card.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real

abbrev Modes := Finset ℕ

def energy (a e : ℝ) (u : Modes) := e + ∑ i ∈ u, ((i:ℝ)+a)

def band (b a s : ℝ) := ∏' n, (1 + s * level b a n)

def trace (b a s e : ℝ) := exp (-b*e) * band b a s

def ns (b : ℝ) := trace b (1/2) 1 (-1/48)

def twisted (b : ℝ) := trace b (1/2) (-1) (-1/48)

def periodic (b : ℝ) := trace b 1 1 (1/24)

variable {b : ℝ}

theorem states (hb : 0 < b) (a s e : ℝ) :
    HasSum (fun u : Modes => s^u.card * exp (-b * energy a e u)) (trace b a s e) := by
  have h := summable_finsetProd_of_summable_norm ((level_sum hb a).mul_left s).norm
  rw [trace,band,tprod_one_add h]
  apply (h.hasSum.mul_left _).congr_fun
  intro u
  rw [energy,mul_add,Finset.mul_sum,exp_add,exp_sum,Finset.prod_mul_distrib,Finset.prod_const]
  unfold level
  ring

theorem split (hb : 0 < b) : band b (1/2) (-1) * euler b = euler (b/2) := by
  symm
  apply HasProd.tprod_eq
  apply HasProd.even_mul_odd
  · apply (level_test hb (1/2) (-1)).hasProd.congr_fun
    intro n
    simp only [level,neg_one_mul,sub_eq_add_neg]
    push_cast
    ring_nf
  apply (euler_product hb).congr_fun
  intro n
  simp only [level]
  push_cast
  ring_nf

theorem pair (hb : 0 < b) (a : ℝ) :
    band b a 1 * band b a (-1) = band (2*b) a (-1) := by
  rw [band,band,← (level_test hb a 1).tprod_mul (level_test hb a (-1)),band]
  apply tprod_congr
  intro n
  have h : level (2*b) a n = level b a n * level b a n := by
    rw [level,level,← exp_add]
    ring_nf
  rw [h]
  ring

theorem whole (b : ℝ) : band b 1 (-1) = euler b := by
  simp only [band,neg_one_mul,euler,sub_eq_add_neg]

theorem twisted_formula (hb : 0 < b) :
    twisted b * dedekind b = dedekind (b/2) := by
  rw [twisted,trace,dedekind,dedekind,mul_mul_mul_comm,split hb,← exp_add]
  ring_nf

theorem periodic_formula (hb : 0 < b) :
    periodic b * dedekind b = dedekind (2*b) := by
  have p := pair hb 1
  rw [whole,whole] at p
  rw [periodic,trace,dedekind,dedekind,mul_mul_mul_comm,p,← exp_add]
  ring_nf

theorem ns_formula (hb : 0 < b) :
    ns b * (dedekind (b/2) * dedekind (2*b)) = dedekind b ^ 2 := by
  have p : ns b * twisted b = twisted (2*b) := by
    rw [ns,twisted,twisted,trace,trace,trace,mul_mul_mul_comm,pair hb,← exp_add]
    ring_nf
  rw [← twisted_formula hb,← mul_assoc,← mul_assoc,p,mul_right_comm,
    twisted_formula (by positivity : 0 < 2*b),mul_div_cancel_left₀ _ (two_ne_zero' ℝ),sq]

end
end Theory.ThermalCircle
