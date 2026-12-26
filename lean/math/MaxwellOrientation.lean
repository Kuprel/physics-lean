import math.MaxwellPullback

/-!
# Change of constitutive matrix including orientation-reversing coordinates
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
variable {Z W U V J : Mat} {σ : ℝ}

theorem volume_change (h : Z * W = 1) (k : U * V = 1)
    (e : metric Z = Jᵀ * metric U * J) :
    Z.det⁻¹ ^ 2 = |J.det| * (U.det⁻¹ ^ 2) := by
  rw [← volume h,← volume k,e,det_mul,det_mul,det_transpose,
    show J.det * (metric U).det * J.det = J.det ^ 2 * (metric U).det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem metric_nonsingular (h : Z * W = 1) (k : U * V = 1)
    (e : metric Z = Jᵀ * metric U * J) : J.det ≠ 0 := by
  intro hz
  have q := volume_change h k e
  rw [hz,abs_zero,zero_mul] at q
  exact pow_ne_zero _ (inv_ne_zero (nonsingular h)) q

theorem gram_change (h : Z * W = 1) (k : U * V = 1)
    (e : metric Z = Jᵀ * metric U * J) (s : σ * |J.det| = J.det) :
    gram Z * J.adjugate = σ • (Jᵀ * gram U) := by
  apply (smul_right_injective Mat (pow_ne_zero 2 (inv_ne_zero (nonsingular h))))
  dsimp only
  rw [← smul_mul_assoc,← metric,e,Matrix.mul_assoc,mul_adjugate,mul_smul_comm,mul_one,
    metric,mul_smul_comm,smul_smul,smul_smul,← s,volume_change h k e]
  congr 1
  ring

theorem sign_squared (h : J.det ≠ 0) (s : σ * |J.det| = J.det) : σ * σ = 1 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  calc
    σ * σ * J.det ^ 2 = (σ * |J.det|) ^ 2 := by rw [mul_pow,sq_abs,sq σ]
    _ = _ := by rw [s,one_mul]

def MetricChange (F E : Frame) (φ : Transition) (σ : ℝ) (p : Event) :=
  metric (F.Z p) = (jac φ p.2)ᵀ * metric (E.Z (liftSpace φ p)) * jac φ p.2 ∧
    σ * |(jac φ p.2).det| = (jac φ p.2).det

theorem area_pull (h : J.det ≠ 0) (b : Space) :
    Jᵀ * areaMatrix b * J = areaMatrix (J.adjugate *ᵥ b) := by
  have e := area_transform Jᵀ (J.adjugate *ᵥ b)
  rw [← mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_adjugate,smul_mulVec,
    one_mulVec,area_scale,mul_smul_comm,smul_mul_assoc,det_transpose] at e
  exact (smul_right_injective Mat h) e

def spacetimeJac (J : Mat) : Tensor := fromBlocks 1 0 0 J

theorem pull_tensor (h : J.det ≠ 0) (e b : Space) :
    (spacetimeJac J)ᵀ * lowered e b * spacetimeJac J =
      lowered (Jᵀ *ᵥ e) (J.adjugate *ᵥ b) := by
  have f : (spacetimeJac J)ᵀ = split (-Jᵀ) := by
    simp [spacetimeJac,fromBlocks_transpose,split]
  have g := split_raise (-Jᵀ) e b
  rw [← f,transpose_transpose,neg_mulVec,neg_neg,neg_mul,transpose_neg,transpose_transpose,
    neg_mul_neg,area_pull h] at g
  exact g

theorem field_change (h : Z * W = 1) (k : U * V = 1)
    (e : metric Z = Jᵀ * metric U * J) (s : σ * |J.det| = J.det) (D B : Space) :
    lowered (gram Z *ᵥ (σ • J.adjugate *ᵥ D)) (J.adjugate *ᵥ B) =
    (spacetimeJac J)ᵀ * lowered (gram U *ᵥ D) B * spacetimeJac J := by
  have hj := metric_nonsingular h k e
  rw [pull_tensor hj,mulVec_smul,mulVec_mulVec,gram_change h k e s,smul_mulVec,
    smul_smul,sign_squared hj s,one_smul,mulVec_mulVec]



def orientation (J : Mat) : ℝ := if 0 < J.det then 1 else -1

theorem orientation_spec (J : Mat) : orientation J * |J.det| = J.det := by
  unfold orientation
  split_ifs with h
  · rw [one_mul,abs_of_pos h]
  rw [neg_one_mul,abs_of_nonpos (le_of_not_gt h),neg_neg]

theorem orientation_local {φ : Transition} {p : Event}
    (h : ContDiffAt ℝ ∞ φ p.2) (hn : (jac φ p.2).det ≠ 0) :
    ∀ᶠ q in 𝓝 p, orientation (jac φ q.2) = orientation (jac φ p.2) := by
  have c : ContinuousAt (fun q : Event => (jac φ q.2).det) p := by
    have s : ContinuousAt (jac φ) p.2 := continuousAt_pi.mpr fun i =>
      continuousAt_pi.mpr fun j => (jac_smooth h i j).continuousAt
    exact (continuous_id.matrix_det (n:=Index) (R:=ℝ)).continuousAt.comp
      (s.comp continuousAt_snd)
  rcases lt_or_gt_of_ne hn with l|l
  · filter_upwards [c.eventually_lt continuousAt_const l] with q hq
    simp only [orientation,ite_eq_right (not_lt.mpr hq.le),ite_eq_right (not_lt.mpr l.le)]
  filter_upwards [continuousAt_const.eventually_lt c l] with q hq
  simp only [orientation,ite_eq_left hq,ite_eq_left l]


end
end Theory.CurvedMaxwell
