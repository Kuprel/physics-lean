import FromAxioms.BackwardNullAverage
import FromAxioms.FiniteCutReduction

/-!
# Averaging a bounded preparation in a half-sided algebra

Average the orbit of each input vector. The resulting bounded operator
commutes with the commutant by linearity of the integral. This keeps
it in the same von Neumann algebra under backward translation and
does not require continuity in the operator norm.
-/
namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}

theorem past_operator (M : VonNeumannAlgebra H) (B : ℝ → H →L[ℂ] H)
    (cont : ∀ x, Continuous (fun s => B s x)) (loc : ∀ s, s ≤ 0 → B s ∈ M)
    {C : ℝ} (hp : 0 ≤ C) (b : ∀ s x, ‖B s x‖ ≤ C * ‖x‖) {ε : ℝ} (he : 0 < ε) :
    ∃ T : M.toStarSubalgebra, ‖T.val‖ ≤ C ∧
      ∀ x, T.val x = ε⁻¹ • ∫ s in -ε..0, B s x := by
  let F : H →ₗ[ℂ] H :=
    { toFun := fun x => ε⁻¹ • ∫ s in -ε..0, B s x
      map_add' := by
        intro x y
        simp_rw [map_add,intervalIntegral.integral_add
          ((cont x).intervalIntegrable _ _) ((cont y).intervalIntegrable _ _),smul_add]
      map_smul' := by
        intro c x
        simp only [map_smul,intervalIntegral.integral_smul,RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hb (x : H) : ‖F x‖ ≤ C * ‖x‖ := by
    change ‖ε⁻¹ • (∫ s in -ε..0, B s x)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr he).le]
    have e := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=-ε) (b:=0) (f:=fun s => B s x) (fun s _ => b s x)
    rw [sub_neg_eq_add,zero_add,abs_of_pos he] at e
    exact (inv_mul_le_iff₀ he).mpr (e.trans_eq (mul_comm _ _))
  let T := F.mkContinuous C hb
  have hm : T ∈ M.carrier := by
    rw [← M.centralizer_centralizer']
    intro Y hy
    apply ContinuousLinearMap.ext
    intro z
    symm
    change ε⁻¹ • (∫ s in -ε..0, B s (Y z)) = Y (ε⁻¹ • ∫ s in -ε..0, B s z)
    rw [Y.map_smul_of_tower,← Y.intervalIntegral_comp_comm ((cont z).intervalIntegrable _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_nonpos.mpr he.le)]
    exact fun s hs => DFunLike.congr_fun (hy _ (loc s hs.2)) z
  exact ⟨⟨T,hm⟩,ContinuousLinearMap.opNorm_le_bound _ hp hb,fun _ => rfl⟩

end
end FromAxioms.RelativeGraph
