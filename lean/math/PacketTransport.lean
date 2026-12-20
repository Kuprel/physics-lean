import math.PacketChart
import math.SpatialEmbedding

/-!
# Transporting the normalized interior probes

Multiplying the evaluation vector by the rank cancels the inverse
rank in each normalized coefficient. After the canonical embedding
the resulting transition is the partial sum of the same infinite
observable, including on the multiparticle subspace.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.TraceBasis BosonLevels
open scoped InnerProductSpace ComplexConjugate

def scalarObs (n : ℕ) (q : Address) :=
  switch (vacuum (allowed n)) ((n:ℂ) • finitePacket n (position q))

def matrixObs (n : ℕ) [NeZero n] (q : Address) :=
  switch (empty n) ((n:ℂ) • tracePacket n (position q))

theorem scalarObs_cont (n : ℕ) : Continuous (scalarObs n) := by
  have h := position_cont
  apply (uniformly _).continuous.comp
  unfold finitePacket component
  fun_prop

theorem no_ground : (0 : Occupation) ∉ Set.range oneIndex := by
  rintro ⟨j,h⟩
  simp [oneIndex] at h

theorem probe_at (q : Address) : probe q ground = packet 1 (stage_inside q) := by
  rw [probe,position,at_point (stage_inside q)]
  refine switch_on_first ground _ (BosonLevels.orthonormal.1 (0 : Occupation)) ?_
  rw [← inner_conj_symm]
  change conj ⟪basis 0,packet 1 (stage_inside q)⟫_ℂ = _
  rw [read_basis,packet,OccupationEmbedding.embed_apply,
    OccupationEmbedding.miss _ _ no_ground,map_zero]

theorem finite_at (n : ℕ) (q : Address) :
    scalarObs n q (vacuum (allowed n)) = (n:ℂ) • finitePacket n (position q) := by
  rw [scalarObs]
  refine switch_on_first _ _ ?_ ?_
  · change ‖basis (0 : Occupation)‖ = 1
    exact BosonLevels.orthonormal.1 _
  change ⟪(n:ℂ) • (finitePacket n (position q)).val,basis 0⟫_ℂ = 0
  rw [inner_smul_left,← inner_conj_symm]
  rw [read_basis,zero_off _ no_ground,map_zero,mul_zero]

variable {n : ℕ} [NeZero n]

theorem matrixObs_cont (n : ℕ) [NeZero n] : Continuous (matrixObs n) := by
  have h := position_cont
  apply (uniformly _).continuous.comp
  unfold tracePacket component
  fun_prop

theorem finite_value (n : ℕ) [NeZero n] (z : ℂ) :
    ((n:ℂ) • finitePacket n z).val = sumModes (n-1) z := by
  rw [finitePacket,Finset.smul_sum,Submodule.coe_sum,sumModes,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,rescale,Submodule.coe_smul,retained_value]
  rfl

theorem compare_probe (q : Address) (x : Capped n) :
    toMatrix n (scalarObs n q x) = matrixObs n q (toMatrix n x) := by
  rw [scalarObs, matrixObs, ← compare_vacuum, ← packet_image, ← map_smul]
  exact switch_map (toMatrix n).toLinearIsometry _ _ _

theorem matrix_at (q : Address) :
    matrixObs n q (empty n) = (n:ℂ) • tracePacket n (position q) := by
  rw [← compare_vacuum,← compare_probe,finite_at,map_smul,packet_image]

theorem include_probe (q : Address) (x : Capped n) :
    (scalarObs n q x).val = cutoff (n-1) q x.val := by
  rw [cutoff,← finite_value]
  exact switch_map (Capped n).subtypeₗᵢ _ _ _

end
end Theory.KaluzaKlein
