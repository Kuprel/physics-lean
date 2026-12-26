import math.EventSphericalReading

/-!
# The same arithmetic clock works without a vacuum equation

The quantity called large in the vacuum decoder is now minus the
sum of the radial and tangential tides. The clock needs exactly this
combination, even when the third tide is different.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Matrix Orbital Orbital.Solver JacobiEvolution.Coupled.Full
open Orbital.Circle (last top)

namespace Site
variable (S : Site)

theorem drift : Drift S.tides S.generator
    (top (-2*S.spin)) (last (-(S.radial+S.a))) (last (S.a-S.radial))
    (top (-(S.a-S.radial)*S.spin)) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [generator,top,last]
    nlinarith [S.spin_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,tides,top,last,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [generator,top,last]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,tides,top,last,Matrix.mul_apply,Fin.sum_univ_succ]
    linear_combination (S.a-S.radial)*S.spin_sq
  · intro k
    have e := congrArg (fun M : Mat => M 2 2) k
    simp [last] at e
    linarith [S.ordering.1]

theorem scale_eq : scale S.generator S.tides = S.a-S.radial := by
  rw [scale,S.small_eq,S.large_eq]
  ring

theorem projection_eq :
    projection S.generator S.tides = last (S.a*(S.a-S.radial)) := by
  rw [projection,S.small_eq,S.large_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator,tides,last,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals first | ring1 | linear_combination (S.a-S.radial)*S.spin_sq

theorem drift_axes :
    let W := S.generator
    let K := S.tides
    Drift K W (X W K) (Y W K) (P W K) (R W K) := by
  let v := S.a*(S.a-S.radial)
  have n : 0 < v := mul_pos S.ha (sub_pos.mpr S.ordering.1)
  have d := S.drift
  have h : Drift S.tides S.generator
      (v • top (-2*S.spin)) (v • last (-(S.radial+S.a)))
      (v • last (S.a-S.radial)) (v • top (-(S.a-S.radial)*S.spin)) := by
    constructor
    · rw [Matrix.mul_smul,← smul_add,d.first]
    · rw [Matrix.mul_smul,Matrix.mul_smul,← smul_sub,d.second]
    · rw [Matrix.mul_smul,← smul_add,d.fixed,smul_zero]
    · rw [Matrix.mul_smul,Matrix.mul_smul,← smul_sub,d.rest,smul_zero]
    · exact smul_ne_zero n.ne' d.live
  dsimp only [X,Y,P,R,moment]
  rw [S.projection_eq,S.scale_eq,S.large_eq]
  convert h using 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [generator,top,last,v] <;> ring

theorem drift_frame {Q : Mat} (o : Q * Qᵀ = 1) :
    let W := basis Q S.generator
    let K := basis Q S.tides
    Drift K W (X W K) (Y W K) (P W K) (R W K) := by
  have b (r : ℝ) (A : Mat) : r • basis Q A = basis Q (r • A) := by
    rw [basis,basis,Matrix.mul_smul,Matrix.smul_mul]
  simp only [X,Y,P,R,moment,scale,small_change o,large_change o,
    projection_change o,change_mul o,b]
  exact drift_change o S.drift_axes

end Site

theorem Seen.elapsed_eq {p : Snapshot} {S : Site} {t : ℝ}
    (d : Seen p S t) (g : Good p) : elapsed p = t := by
  obtain ⟨Q,o,e⟩ := d
  obtain ⟨w,k⟩ := Seen.recovered g o e
  have chain : Drift ((S.experiment Q).K 0) (S.rotation Q)
      (X (omega p) (force p)) (Y (omega p) (force p))
      (P (omega p) (force p)) (R (omega p) (force p)) := by
    rw [w,k]
    change Drift (S.matrix Q 0) _ _ _ _ _
    rw [Site.matrix,Site.rotate_zero,one_mul]
    exact S.drift_frame o
  subst p
  have l := (S.rotating Q o).elapsed (S.rotation_skew Q) chain t
  have b := chain.live
  rw [ne_eq,← trace_conjTranspose_mul_self_eq_zero_iff,conjTranspose_eq_transpose_of_trivial] at b
  simp only [elapsed,output_eq,l,trace_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ _ b

end
end Theory.EventGeometry.Spherical
