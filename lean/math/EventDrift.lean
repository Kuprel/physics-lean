import math.EventRotationFlow

/-!
# Reading elapsed time from a linearly drifting solution

In rotating axes, choose a length-two Jordan chain at zero. Relative
to the stationary member, the second member drifts linearly. Taking
a matrix inner product removes the unknown rotation exactly.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Raychaudhuri
open scoped Matrix.Norms.Operator

variable {m : ℕ}

structure Drift (K Ω X Y P Q : Screen m) : Prop where
  first : Ω * X + Y = P
  second : Ω * Y - K * X = Q
  fixed : Ω * P + Q = 0
  rest : Ω * Q - K * P = 0
  live : P ≠ 0

variable {K Ω X Y P Q : Screen m}

theorem Drift.injective (h : Drift K Ω X Y P Q) :
    Function.Injective (fun t : ℝ => t • (Pᵀ * P)) := by
  have e : Pᵀ * P ≠ 0 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P,ne_eq,Matrix.conjTranspose_mul_self_eq_zero]
    exact h.live
  exact smul_left_injective ℝ e

variable [NeZero m] {F : Tidal m} (h : Rotating F Ω) (s : Ωᵀ = -Ω)
  (d : Drift (F.K 0) Ω X Y P Q)

include h d in
theorem Rotating.motion_pair (t : ℝ) :
    velocity F P Q t = -(Ω * path F P Q t) ∧
    velocity F X Y t = path F P Q t - Ω * path F X Y t := by
  have a := h.identity P Q t
  have b := h.identity X Y t
  rw [d.fixed,d.rest,show path F 0 0 t = 0 from by simp [path]] at a
  rw [d.first,d.second] at b
  exact ⟨eq_neg_of_add_eq_zero_right a,eq_sub_of_add_eq ((add_comm _ _).trans b)⟩

include h s d in
theorem Rotating.fixed_norm (t : ℝ) :
    (path F P Q t)ᵀ * path F P Q t = Pᵀ * P := by
  have hx (u : ℝ) := (solves F P Q u).velocity
  have step (u : ℝ) : HasDerivAt (fun r => (path F P Q r)ᵀ * path F P Q r) 0 u := by
    apply (hasDerivAt_mul (Holography.hasDerivAt_transpose (hx u)) (hx u)).congr_deriv
    rw [(h.motion_pair d u).1,transpose_neg,transpose_mul,s]
    noncomm_ring
  have e := is_const_of_deriv_eq_zero (fun u => (step u).differentiableAt)
    (fun u => (step u).deriv) t 0
  simpa only [(zero F P Q).1] using e

include h s d in
theorem Rotating.elapsed (t : ℝ) :
    (path F P Q t)ᵀ * path F X Y t - Pᵀ * X = t • (Pᵀ * P) := by
  have step (u : ℝ) : HasDerivAt (fun r =>
      (path F P Q r)ᵀ * path F X Y r - r • (Pᵀ * P)) 0 u := by
    have a := Holography.hasDerivAt_transpose (solves F P Q u).velocity
    have b := (solves F X Y u).velocity
    apply ((hasDerivAt_mul a b).sub ((hasDerivAt_id' u).smul_const (Pᵀ * P))).congr_deriv
    rw [(h.motion_pair d u).1,(h.motion_pair d u).2,transpose_neg,transpose_mul,s,
      one_smul,← h.fixed_norm s d u]
    noncomm_ring
  have e := is_const_of_deriv_eq_zero (fun u => (step u).differentiableAt)
    (fun u => (step u).deriv) t 0
  simp only [(zero F P Q).1,(zero F X Y).1,zero_smul,sub_zero] at e
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))

end
end Theory.JacobiEvolution.Coupled.Full
