import math.MuonAngle

/-!
# Rest-frame Dalitz triangle from the angular integral

The upper cuts on r,s follow from the positive outgoing energies.
Change integration order on bounded boxes. At given u and r the
allowed s interval has length r when 0 < r < u/2.
-/
namespace Theory.MuonDecay
open MeasureTheory Set Real
noncomputable section

private theorem swap {a b c d : ℝ} (A : Set (ℝ × ℝ)) (ha : MeasurableSet A)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ x in Ioo a b, ∫ y in Ioo c d, A.indicator f (x,y)) =
      ∫ y in Ioo c d, ∫ x in Ioo a b, A.indicator f (x,y) := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have h : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact (h.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator ha

def density (G m r u : ℝ) := weight G m r u / (8*(2*π)^5)
def slice (G m r s u : ℝ) := (triangle r s).indicator (density G m r) u

def strip (G m r u : ℝ) := if r < u/2 then r * density G m r u else 0

theorem inner_swap (G m ε r : ℝ) :
    (∫ s in Ioo 0 (m+ε), ∫ u in Ioo m (m+ε), slice G m r s u) =
      ∫ u in Ioo m (m+ε), ∫ s in Ioo 0 (m+ε), slice G m r s u := by
  let A := {p : ℝ × ℝ | p.2 ∈ triangle r p.1}
  have h : MeasurableSet A := by
    simp only [A,triangle,mem_inter_iff,mem_ofPred_eq,ofPred_and]
    repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | fun_prop
  exact swap A h (fun p => density G m r p.2) (by unfold density weight; fun_prop)

theorem inner (G : ℝ) {m ε r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo m (m+ε)) :
    (∫ s in Ioo 0 (m+ε), slice G m r s u) = strip G m r u := by
  by_cases h : r < u/2
  · have e : (fun s => slice G m r s u) =
        (Ioo (u/2-r) (u/2)).indicator (fun _ => density G m r u) := by
      funext s
      simp only [slice,triangle,Set.indicator,mem_ofPred_eq,mem_Ioo,h,true_and]
      split_ifs <;> grind
    have sub : Ioo (u/2-r) (u/2) ⊆ Ioo 0 (m+ε) := by
      exact Ioo_subset_Ioo (by linarith) (by linarith [hu.2])
    rw [e,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right sub,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const,smul_eq_mul,strip,ite_eq_left h]
    ring
  · simp [slice,triangle,Set.indicator,h,strip]

theorem outer_swap (G m ε : ℝ) :
    (∫ r in Ioo 0 (m+ε), ∫ u in Ioo m (m+ε), strip G m r u) =
      ∫ u in Ioo m (m+ε), ∫ r in Ioo 0 (m+ε), strip G m r u := by
  let A := {p : ℝ × ℝ | p.1 < p.2/2}
  exact swap A (measurableSet_lt (by fun_prop) (by fun_prop)) (fun p =>
    p.1 * density G m p.1 p.2) (by unfold density weight; fun_prop)

theorem outer (G : ℝ) {m ε u : ℝ} (hm : 0 < m) (hu : u ∈ Ioo m (m+ε)) :
    (∫ r in Ioo 0 (m+ε), strip G m r u) =
      ∫ r in (0:ℝ)..(u/2), r * density G m r u := by
  have e : (fun r => strip G m r u) = (Iio (u/2)).indicator
      (fun r => r * density G m r u) := rfl
  have t : Ioo 0 (m+ε) ∩ Iio (u/2) = Ioo 0 (u/2) := by
    ext r
    simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,by linarith [hu.2,h.1,h.2]⟩,h.2⟩
  rw [e,setIntegral_indicator measurableSet_Iio,t,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [hu.1])]

end
end Theory.MuonDecay
