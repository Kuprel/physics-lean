import math.ElectromagneticVariation
import math.EinsteinMaxwell

/-!
# One null probe and the two variations of a radiation wave

In the wave geometry the incoming null vector pairs to one with the
parallel null direction. Its Ricci contraction suffices to test the
Einstein equation for pure radiation, pointwise, without linearizing
the metric. The explicit smooth family is stationary in every gauge.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature FirstOrderAction PalatiniVariation

variable {A : Type*} [CommRing A] [Algebra ℝ A] (W : Wave A)

def incoming : Fin 4 → A := ![1,-W.H,0,0]

theorem null_pair :
    W.incoming ⬝ᵥ (W.patch.g *ᵥ W.incoming) = 0 ∧
    W.incoming ⬝ᵥ (W.patch.g *ᵥ ![0,1,0,0]) = 1 := by
  simp [incoming,patch,metric,mulVec,dotProduct,Fin.sum_univ_four]

theorem ricci_reading :
    W.incoming ⬝ᵥ (W.patch.Ric *ᵥ W.incoming) = -W.laplacian := by
  rw [ricci_matrix]
  simp [incoming,mulVec,dotProduct,Fin.sum_univ_four]

theorem energy_reading (X Y : A) :
    W.incoming ⬝ᵥ (Maxwell.stress W.patch.g W.patch.inv (radiation X Y) *ᵥ W.incoming)
      = X ^ 2 + Y ^ 2 := by
  change _ ⬝ᵥ (Maxwell.stress (metric W.H) (inverse W.H) _ *ᵥ _) = _
  rw [radiation_stress]
  simp [incoming,beam,mulVec,dotProduct,Fin.sum_univ_four]

/-- The cosmological term is fixed by the trace. The remaining
equation is detected by one contraction of each tensor. -/
theorem single_probe [Nontrivial A] (X Y : A) (Λ κ : ℝ) :
    let T := Maxwell.stress W.patch.g W.patch.inv (radiation X Y)
    W.patch.Equation Λ κ T ↔ Λ = 0 ∧
      W.incoming ⬝ᵥ (W.patch.Ric *ᵥ W.incoming) = κ • (W.incoming ⬝ᵥ (T *ᵥ W.incoming)) := by
  dsimp only
  rw [W.ricci_reading, W.energy_reading]
  exact W.einstein_maxwell X Y Λ κ

theorem volume : Volume W.δ W.patch.connection 1 := by
  intro i
  rw [W.connection,W.trace_symbols]
  simp

/-- Test the metric and potential parts of the action by their null
energy and vanishing electric current, respectively. -/
theorem extremal_wave [Nontrivial A] (U : Fin 4 → A) (κ : ℝ) {X Y : A}
    (hf : Maxwell.fieldStrength W.δ U = radiation X Y) :
    W.patch.extremal 1 0 κ 0 0 U ↔
      -W.laplacian = κ • (X^2 + Y^2) ∧
      Maxwell.current W.δ W.patch.connection W.patch.inv (radiation X Y) = 0 := by
  rw [W.patch.extremal_iff _ _ _ _ _ _ isUnit_one W.volume (by simp)]
  have h := W.einstein_maxwell X Y 0 κ
  simp only [Patch.Equation,zero_smul,add_zero,true_and] at h
  change W.patch.G + (0 : A) • W.patch.g =
      κ • (Maxwell.stress (metric W.H) (inverse W.H) (Maxwell.fieldStrength W.δ U) + 0) ∧
      Maxwell.current W.δ W.patch.connection W.patch.inv (Maxwell.fieldStrength W.δ U) = 0 ↔ _
  rw [hf, zero_smul, add_zero, add_zero, h]

variable (a b p q : Profile) (κ : ℝ) (χ : SmoothFn 4)

def gauged := potential a b + Maxwell.grad (smoothD 4) χ

theorem stationary :
    (coupled a b p q κ).patch.extremal 1 0 κ 0 0 (gauged a b χ) := by
  let V := coupled a b p q κ
  apply (V.extremal_wave _ κ (strength_gauge a b χ)).mpr
  refine ⟨poisson a b p q κ, ?_⟩
  rw [← strength_gauge a b χ]
  exact source_free a b p q κ χ

/-- For the actual solution the field has both Maxwell equations and
zero stress divergence. This last conclusion includes κ = 0. -/
theorem field_laws :
    let W := coupled a b p q κ
    let F := Maxwell.fieldStrength W.δ (gauged a b χ)
    (∀ i j k, nablaLow W.δ W.patch.connection i F j k +
      nablaLow W.δ W.patch.connection j F k i + nablaLow W.δ W.patch.connection k F i j = 0) ∧
      Maxwell.current W.δ W.patch.connection W.patch.inv F = 0 ∧
      W.patch.div (Maxwell.stress W.patch.g W.patch.inv F) = 0 := by
  let V := coupled a b p q κ
  exact ⟨Maxwell.homogeneous_maxwell_covariant _ _ V.commute V.patch.torsion _,
    source_free a b p q κ χ, V.patch.conserved_light _ (source_free a b p q κ χ)⟩

end
end Theory.EinsteinGeometry.Wave
