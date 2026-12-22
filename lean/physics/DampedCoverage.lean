import physics.DampedEquation
import math.LaplaceSpread
import math.LaplaceContinuum

/-!
# No missing interval in a reduced energy measure

The inverse-square term adds a convolution over each open
half-line above a contributing mass. This forces the reduced law
to charge every Borel set of positive length above the threshold.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem spreads (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν ∗ linear (35/4) ≤ weighted ν (shiftedSquare A.rate) :=
  convolution_bound r A.rate_nonneg (MassLaplace.supported.mp (support d a r))
    (by norm_num) (force_positive d a) (fun _ h => second_eq r h)

theorem controls_length (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    volume.restrict (Ioi A.rate) ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s k h => ?_
  rw [Measure.restrict_apply k]
  apply (continuum_null (by norm_num : (0:ℝ) < 35/4) k
    (fun _ => threshold d a r)).mp
  exact (spreads d a r).absolutelyContinuous (withDensity_absolutelyContinuous _ _ h)

theorem full_support (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν.support = Ici A.rate := by
  apply Set.Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Ici
    (show Ici A.rate ∈ ae ν from MassLaplace.supported.mp (support d a r)))
  intro x h
  rw [Measure.mem_support_iff_forall]
  intro u w
  obtain ⟨l,b,⟨p,q⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
  by_contra! v
  have z := controls_length d a r (nonpos_iff_eq_zero.mp v)
  have y := measure_mono_null (Ioo_subset_Ioo_left p.le |>.trans k) z
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo x b ⊆ Ioi A.rate from fun _ i =>
      lt_of_le_of_lt h i.1)] at y
  rw [Real.volume_Ioo] at y
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr q)).ne' y

end
end Theory.DampedRadial
