import math.BMNDiagramProjective

/-!
# Integrability of the common majorant on the four-dimensional cube
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Real Set MeasureTheory

def segment : Measure ℝ := volume.restrict (Ioc 0 1)
def cube : Measure Point := (segment.prod segment).prod (segment.prod segment)

theorem pair_ae : ∀ᵐ x ∂(segment.prod segment), x.1 ∈ Ioc (0:ℝ) 1 ∧ x.2 ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ z ∂segment, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem inside_ae : ∀ᵐ x ∂cube, inside x := by
  unfold cube
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair_ae,
    Measure.quasiMeasurePreserving_snd.ae pair_ae] with x h k
  exact ⟨h.1,h.2,k⟩

def major (x : Point) := 40*product x^(-(7:ℝ)/8)

theorem major_integrable : Integrable major cube := by
  have a : Integrable (fun x : ℝ => x^(-(7:ℝ)/8)) segment :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -7/8))
  have h := a.mul_prod a
  refine ((h.mul_prod h).const_mul 40).congr ?_
  filter_upwards [inside_ae] with x hx
  rcases hx with ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩,⟨hd,_⟩⟩
  rw [major,product,mul_rpow (mul_nonneg ha.le hb.le) (mul_nonneg hc.le hd.le),
    mul_rpow ha.le hb.le,mul_rpow hc.le hd.le]

end
end Theory.PlaneWave.Diagram
