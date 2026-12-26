import Mathlib
import math.Irreducible

/-!
# Relative state counts from quantum transitions

A unitary scatters two finite sectors of equal total energy.
In one sector an incoming quantum is present and the hole has
lower mass. In the other the hole has higher mass. Use the uniform
mixed preparation within each sector. Equality of total crossing
weights follows from unitarity with no entrywise time symmetry.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

open Matrix
open scoped ComplexConjugate

abbrev Sectors (n m : ℕ) := Fin n ⊕ Fin m
structure Scatter (n m : ℕ) where
  mat : Matrix.unitaryGroup (Sectors n m) ℂ

namespace Scatter
variable {n m : ℕ} (U : Scatter n m)

def chance (i j : Sectors n m) := Complex.normSq (U.mat i j)
def absorb := (∑ j : Fin n, ∑ i : Fin m, U.chance (.inr i) (.inl j)) / (n:ℝ)
def emit := (∑ i : Fin m, ∑ j : Fin n, U.chance (.inl j) (.inr i)) / (m:ℝ)

theorem row (i : Sectors n m) : ∑ j, U.chance i j = 1 := by
  have h : U.mat.val * star U.mat.val = 1 := Unitary.coe_mul_star_self U.mat
  have a := congr_fun (congr_fun h i) i
  simpa [chance,Matrix.mul_apply,star_apply,Complex.star_def,Complex.mul_conj] using
    congrArg Complex.re a

theorem col (j : Sectors n m) : ∑ i, U.chance i j = 1 := by
  have h : star U.mat.val * U.mat.val = 1 := Unitary.coe_star_mul_self U.mat
  have a := congr_fun (congr_fun h j) j
  simpa [chance,Matrix.mul_apply,star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self] using
    congrArg Complex.re a

theorem equal_weight :
    (∑ j : Fin n, ∑ i : Fin m, U.chance (.inr i) (.inl j)) =
    (∑ i : Fin m, ∑ j : Fin n, U.chance (.inl j) (.inr i)) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      (U.col (.inl j)).trans (U.row (.inl j)).symm)
  simp only [Sectors,Fintype.sum_sum_type,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f:=fun j i : Fin n => U.chance (.inl i) (.inl j))] at h
  rw [Finset.sum_comm (f:=fun i j => U.chance (.inl j) (.inr i))]
  exact add_left_cancel h

theorem balance (a : 0 < n) (b : 0 < m) :
    (n:ℝ)*U.absorb = (m:ℝ)*U.emit := by
  rw [absorb,emit,U.equal_weight,mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity)]

theorem ratio (a : 0 < n) (b : 0 < m) (r : 0 < U.emit) :
    U.absorb/U.emit = (m:ℝ)/n := by
  rw [div_eq_div_iff r.ne' (by positivity),mul_comm]
  exact U.balance a b

theorem sizes (a : 0 < n) (b : 0 < m) (r : 0 < U.emit) :
    log (U.absorb/U.emit) = log m - log n := by
  rw [U.ratio a b r,log_div (by positivity) (by positivity)]

end Scatter

end
end Theory.EventGeometry.Entropy
