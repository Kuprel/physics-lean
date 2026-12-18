import math.PhotonCone

/-!
# Support of the massless cone chart

The chart omits a meridian, an axis and the cone tip. Its closure
nevertheless contains every null momentum with nonnegative energy.
-/
namespace Theory.MaxwellReadings.PhotonCone
noncomputable section
open MeasureTheory SpinFrame LightMeasure Wigner Set

def nullFront : Set Four := {q | 0 ≤ q 0 ∧ Wigner.interval q = 0}

theorem closed_front : IsClosed nullFront := by
  have c : Continuous Wigner.interval := by unfold Wigner.interval; fun_prop
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_eq c continuous_const)

private def ray (v : Momentum) : Four := ![energyOf 0 v,v 0,v 1,v 2]

private theorem continuous_ray : Continuous ray := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [ray,energyOf] <;> fun_prop

private theorem covers (v : Momentum) : ray v ∈ closure (cone '' chart) := by
  let K := ray ⁻¹' closure (cone '' chart)
  have full : ∀ᵐ u : Momentum ∂volume, u ∈ K := by
    filter_upwards [off_meridian] with u hu
    obtain ⟨x,h,rfl⟩ := onto hu
    refine subset_closure (show ray (into x) ∈ cone '' chart from ⟨split x,h,?_⟩)
    rw [← shell h,LightMeasure.coordinates (maps h)]
    rfl
  have mem : v ∈ (volume : Measure Momentum).support := by
    rw [Measure.support_eq_univ]
    exact mem_univ v
  exact Measure.support_subset_of_isClosed (isClosed_closure.preimage continuous_ray) full mem

theorem dense {q : Four} (h : q ∈ nullFront) : q ∈ closure (cone '' chart) := by
  have e : energyOf 0 (spatial q) = q 0 := by
    apply (sq_eq_sq₀ (show 0 ≤ energyOf 0 (spatial q) from Real.sqrt_nonneg _) h.1).mp
    rw [energyOf_sq]
    have a := h.2
    simp [spatial,Wigner.interval] at a ⊢
    linarith
  have eq : ray (spatial q) = q := by
    rw [ray,e]
    ext i
    fin_cases i <;> rfl
  exact eq ▸ covers (spatial q)

end
end Theory.MaxwellReadings.PhotonCone
