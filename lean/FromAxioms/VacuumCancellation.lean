import FromAxioms.ComponentSplit

/-!
# Vacuum cancellation as an identity of formal perturbation series

The coefficient of order n is summed over all allowed diagrams, once
per component multiset. The component split gives the convolution with
the vacuum series. The empty diagram has weight one, so dividing by
the vacuum amplitude removes exactly the components with no external leg.
-/
namespace FromAxioms.Diagrams.Components
noncomputable section
open scoped Classical

variable {C : Type*}

namespace Rules
open Finset.HasAntidiagonal PowerSeries

variable (R : Rules C) (P : Counts C → Prop)

def series : PowerSeries ℂ := PowerSeries.mk fun n => ∑ d : R.At P n, R.term d.val

theorem coefficient (n : ℕ) :
    coeff n (R.series P) = ∑ d : R.At P n, R.term d.val := by rw [series,coeff_mk]

theorem convolution : R.series (R.full P) = R.series (R.clean P) * R.series R.empty := by
  apply PowerSeries.ext
  intro n
  rw [coefficient,coeff_mul]
  let w : R.Split P n → ℂ := fun s => R.term s.2.1.val * R.term s.2.2.val
  calc
    _ = ∑ d : R.At (R.full P) n, w (R.separate P n d) :=
      Finset.sum_congr rfl fun d _ => (R.term_split d.val).symm
    _ = ∑ s : R.Split P n, w s := (R.separate P n).sum_comp w
    _ = _ := by
      rw [Fintype.sum_sigma,← Finset.sum_coe_sort (antidiagonal n)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type,coefficient,coefficient,Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]

theorem order_zero {d : Counts C} (he : R.order d = 0) : d = 0 := by
  ext c
  by_contra h
  have h' : d c ≠ 0 := h
  have hp : R.degree c * d c ≤ R.order d :=
    Finset.single_le_sum (f := fun i => R.degree i * d i) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h')
  rw [he] at hp
  exact (Nat.not_lt.mpr hp) (Nat.mul_pos (R.positive c) (Nat.pos_of_ne_zero h'))

theorem vacuum_unit : constantCoeff (R.series R.empty) = 1 := by
  let z : R.At R.empty 0 := ⟨0,by simp [order],by rw [empty,bubbles,Finsupp.filter_zero]⟩
  have hz : ∀ d : R.At R.empty 0, d = z := fun d => Subtype.ext (R.order_zero d.property.1)
  rw [series,constantCoeff_mk,Finset.sum_eq_single z]
  · simp [z,term]
  · exact fun d _ h => (h (hz d)).elim
  · simp

theorem normalized :
    R.series (R.full P) * (R.series R.empty)⁻¹ = R.series (R.clean P) := by
  rw [convolution,mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [vacuum_unit]; exact one_ne_zero),
    mul_one]

end Rules


end
end FromAxioms.Diagrams.Components
