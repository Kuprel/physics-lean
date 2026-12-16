import FromAxioms.CompactDiagonal
import FromAxioms.OccupationCore

/-!
# The compact resolvent at −1

We construct (H + 1)⁻¹, prove the two inverse identities including
membership in the unbounded operator domain, and estimate the operator
norm error from dropping all occupations of energy above n.
-/
namespace FromAxioms.LatticeSpectrum
noncomputable section
open DiagonalEnergy CompletedFock QuantumField Filter Topology
open scoped InnerProductSpace

variable {M : Type*} [Fintype M] (ω : M → ℝ) (hw : ∀ i, 0 < ω i)
include hw

theorem nonneg (s : M →₀ ℕ) : 0 ≤ level ω s :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by positivity)

omit hw in
def coefficient (s : M →₀ ℕ) : ℂ := ((level ω s + 1 : ℝ) : ℂ)⁻¹

theorem coeff_norm (s : M →₀ ℕ) : ‖coefficient ω s‖ = (level ω s + 1)⁻¹ := by
  have := nonneg ω hw s
  rw [coefficient,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

def resolvent : Hilbert M →L[ℂ] Hilbert M :=
  multiplier (coefficient ω) zero_le_one (fun s => by
    rw [coeff_norm ω hw]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (nonneg ω hw s)))

theorem coeff_eq (x : Hilbert M) (s : M →₀ ℕ) :
    (level ω s : ℂ) * resolvent ω hw x s + resolvent ω hw x s = x s := by
  have h : (level ω s + 1 : ℝ) ≠ 0 := by have := nonneg ω hw s; positivity
  rw [resolvent,multiplier_apply,coefficient,← add_one_mul,← Complex.ofReal_one,
    ← Complex.ofReal_add,mul_comm,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h),mul_one]

theorem image (x : Hilbert M) : resolvent ω hw x ∈ (H ω).domain := by
  change Memℓp (fun s => (level ω s : ℂ) * resolvent ω hw x s) 2
  have he : (fun s => (level ω s : ℂ) * resolvent ω hw x s) = ⇑(x - resolvent ω hw x) :=
    funext fun s => eq_sub_of_add_eq (coeff_eq ω hw x s)
  rw [he]
  exact (x - resolvent ω hw x).property

theorem inverse_right (x : Hilbert M) :
    H ω ⟨resolvent ω hw x,image ω hw x⟩ + resolvent ω hw x = x :=
  lp.ext (funext (coeff_eq ω hw x))

theorem inverse_left (x : (H ω).domain) :
    resolvent ω hw (H ω x + x.val) = x.val := by
  apply lp.ext
  funext s
  have he := coeff_eq ω hw x.val s
  rw [resolvent,multiplier_apply] at he ⊢
  change ((level ω s : ℂ) * x.val s + x.val s) * coefficient ω s = x.val s
  rwa [add_mul,mul_assoc]

theorem compact_resolvent : IsCompactOperator ⇑(resolvent ω hw) := by
  classical
  apply compact_of_tail _ (fun n => (finitely_many_levels_below ω hw n).toFinset)
  intro n s hs x
  simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_le] at hs
  rw [resolvent,multiplier_apply,norm_mul,coeff_norm ω hw,mul_comm,one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (add_le_add_left hs.le _)) (norm_nonneg _)


end
end FromAxioms.LatticeSpectrum
