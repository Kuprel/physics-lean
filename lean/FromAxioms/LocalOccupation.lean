import FromAxioms.FermionSea

/-!
# A binary measurement of a smeared fermion mode

For a nonzero test v, measure the occupation of v/‖v‖. Its mean in a
Slater state P is ⟨v,Pv⟩/‖v‖². Detector inefficiency is modelled by
returning a fair coin with probability one half. This keeps the error
strictly positive even if the ideal readout would be perfect.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

def count (P : Op) (v : H) := (⟪v,P v⟫_ℂ).re / ‖v‖^2

theorem Slater.bounds {P : Op} (h : Slater P) (v : H) :
    0 ≤ (⟪v,P v⟫_ℂ).re ∧ (⟪v,P v⟫_ℂ).re ≤ ‖v‖^2 := by
  have he : (⟪v,P v⟫_ℂ).re = ‖P v‖^2 := by
    rw [← h.idem v,← h.symm,inner_self_eq_norm_sq_to_K]
    rw [h.idem]
    change (((‖P v‖:ℂ)^2)).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have hsq := norm_sub_sq (𝕜 := ℂ) v (P v)
  change ‖v - P v‖^2 = ‖v‖^2 - 2 * (⟪v,P v⟫_ℂ).re + ‖P v‖^2 at hsq
  exact ⟨he.symm ▸ sq_nonneg _, by linarith [sq_nonneg ‖v-P v‖]⟩

theorem Slater.probability {P : Op} (h : Slater P) {v : H} (hv : v ≠ 0) :
    count P v ∈ Icc (0:ℝ) 1 := by
  have ht := pow_pos (norm_pos_iff.mpr hv) 2
  exact ⟨div_nonneg (h.bounds v).1 ht.le,(div_le_one ht).mpr (h.bounds v).2⟩

theorem ray_expectation (u v : H) :
    ⟪v,ray u v⟫_ℂ = ↑(‖⟪v,u⟫_ℂ‖^2 / ‖u‖^2 : ℝ) := by
  rw [ray_apply,inner_smul_right,div_mul_eq_mul_div,← inner_conj_symm u v,Complex.conj_mul']
  push_cast
  rfl

def click (D : Setup) (b : Bool) := count (occupied D b) (mode D.detector)

theorem contrast (D : Setup) : click D false < click D true := by
  have hp := norm_pos_iff.mpr D.signal
  have h₁ := norm_pos_iff.mpr D.nonzero.1
  have h₂ := norm_pos_iff.mpr D.nonzero.2.1
  have h₃ := norm_pos_iff.mpr D.nonzero.2.2
  simp only [click,count,occupied,LinearMap.add_apply,LinearMap.sub_apply,inner_sub_right,
    inner_add_right,Complex.sub_re,Complex.add_re,ray_expectation,Complex.ofReal_re,
    D.opposite D.inside,norm_neg]
  apply (div_lt_div_iff_of_pos_right (pow_pos h₃ 2)).mpr
  exact (sub_lt_self _ (by positivity)).trans (lt_add_of_pos_right _ (by positivity))

def noisy (D : Setup) (b : Bool) := 1/4 + click D b/2
def read (D : Setup) (b y : Bool) : ℝ := if y then noisy D b else 1-noisy D b

theorem range_noisy (D : Setup) (b : Bool) : noisy D b ∈ Ioo (0:ℝ) 1 := by
  have h : click D b ∈ Icc (0:ℝ) 1 := (states D b).probability D.nonzero.2.2
  unfold noisy
  constructor <;> linarith [h.1,h.2]

theorem law (D : Setup) : (∀ b y, 0 ≤ read D b y) ∧ (∀ b, ∑ y, read D b y = 1) := by
  constructor
  · intro b y
    cases y
    · exact sub_nonneg.mpr (range_noisy D b).2.le
    · exact (range_noisy D b).1.le
  · intro b
    simp [read]


end
end FromAxioms.NullFermion
