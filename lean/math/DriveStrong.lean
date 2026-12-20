import math.StrongDysonLimit
import math.CompactDrive

/-!
# Stability of every smooth compact-source experiment

Strong convergence of the observables with common norm bound one
suffices. The source may be complex and arbitrarily large.
-/
namespace Theory.CompactDrive
noncomputable section
set_option autoImplicit false
open Filter Topology Set SchrodingerMath.Series
open scoped InnerProductSpace

variable {I ι H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (F : Stone.Flow H) (J : Source I)
  {L : Filter ι} {A : ι → I → H →L[ℂ] H} {B : I → H →L[ℂ] H}

theorem drive_strong (h : ∀ i x, Tendsto (fun l => A l i x) L (𝓝 (B i x))) (t : ℝ) (x : H) :
    Tendsto (fun l => drive F (A l) J t x) L (𝓝 (drive F B J t x)) := by
  simp only [drive_apply]
  apply Tendsto.const_smul
  apply (F.U (-t)).continuous.tendsto _ |>.comp
  exact tendsto_finsetSum _ fun i _ => (h i (F.U t x)).const_smul _

def charge (J : Source I) (t : ℝ) := ∑ i, ‖J.val t i‖

theorem charge_cont : Continuous (charge J) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp J.property.1.continuous).norm

theorem drive_bound (b : ∀ i x, ‖B i x‖ ≤ ‖x‖) (t : ℝ) :
    ‖drive F B J t‖ ≤ charge J t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) ?_
  intro x
  rw [drive_apply,norm_smul,norm_neg,Complex.norm_I,one_mul,LinearIsometryEquiv.norm_map,
    charge,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((b _ _).trans_eq ((F.U t).norm_map x)) (norm_nonneg _)

variable [CompleteSpace H] [L.IsCountablyGenerated]

theorem vector_strong (b : ∀ l i x, ‖A l i x‖ ≤ ‖x‖)
    (h : ∀ i x, Tendsto (fun l => A l i x) L (𝓝 (B i x))) (a t : ℝ) (x : H) :
    Tendsto (fun l => solution (drive F (A l) J) a x t) L (𝓝 (solution (drive F B J) a x t)) := by
  obtain ⟨C,hc⟩ := (isCompact_uIcc (a := a) (b := t)).exists_bound_of_continuousOn
    (charge_cont J).continuousOn
  refine solution_strong (fun l => regular F (A l) J) (drive_strong F J h)
    a x t (abs_nonneg C) ?_
  intro l u hu
  exact (drive_bound F J (b l) u).trans ((Real.le_norm_self _).trans
    ((hc u hu).trans (le_abs_self _)))

theorem functional_strong (b : ∀ l i x, ‖A l i x‖ ≤ ‖x‖)
    (h : ∀ i x, Tendsto (fun l => A l i x) L (𝓝 (B i x))) (x : H) :
    Tendsto (fun l => functional F (A l) x J) L (𝓝 (functional F B x J)) := by
  obtain ⟨r,_,hr⟩ := covered J
  simp_rw [at_radius F _ _ J hr,amplitude]
  exact tendsto_const_nhds.inner (vector_strong F J b h (-r) r x)

end
end Theory.CompactDrive
