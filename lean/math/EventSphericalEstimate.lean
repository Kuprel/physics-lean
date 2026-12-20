import math.EventSpectralStability
import math.EventSphericalReading

/-!
# Stable recovery of the middle and largest tidal eigenvalues

Two arbitrary measuring frames need not align. To compare the
middle eigenvalues, choose a unit direction simultaneously in the
upper two-dimensional eigenspace of one frame and the lower
two-dimensional eigenspace of the other. The estimates use the
maximum absolute row sum norm on matrices.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Matrix Real Orbital
open scoped Matrix.Norms.Operator

structure Axes where
  low : ℝ
  mid : ℝ
  high : ℝ
  rising : low ≤ mid
  ordered : mid ≤ high
  positive : 0 < mid
  Q : Mat
  orthogonal : Q * Qᵀ = 1

namespace Axes
variable (U V : Axes)

def diag := Matrix.diagonal ![U.low,U.high,U.mid]
def force := Solver.basis U.Q U.diag
def q := U.mid/U.high

theorem high_pos : 0 < U.high := U.positive.trans_le U.ordered

theorem symm : U.force.IsSymm := by
  have e : U.diagᵀ = U.diag := Matrix.isSymm_diagonal _
  simp only [force,Solver.basis,IsSymm,transpose_mul,transpose_transpose,e,Matrix.mul_assoc]

theorem value (x : Axis) : x ⬝ᵥ U.force *ᵥ x =
    U.low*((U.Q *ᵥ x) 0)^2 + U.high*((U.Q *ᵥ x) 1)^2 + U.mid*((U.Q *ᵥ x) 2)^2 := by
  rw [force,Solver.basis,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  generalize U.Q *ᵥ x = v
  simp [diag,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.diagonal_apply]
  ring

theorem unit (x : Axis) (n : x ⬝ᵥ x = 1) :
    ((U.Q *ᵥ x) 0)^2 + ((U.Q *ᵥ x) 1)^2 + ((U.Q *ᵥ x) 2)^2 = 1 := by
  simpa [dotProduct,Fin.sum_univ_three,sq] using (rotated_dot U.Q U.orthogonal x).trans n

theorem top (x : Axis) (n : x ⬝ᵥ x = 1) : x ⬝ᵥ U.force *ᵥ x ≤ U.high := by
  rw [U.value]
  linarith only [congrArg (fun t => U.high*t) (U.unit x n),
    mul_le_mul_of_nonneg_right (U.rising.trans U.ordered) (sq_nonneg ((U.Q *ᵥ x) 0)),
    mul_le_mul_of_nonneg_right U.ordered (sq_nonneg ((U.Q *ᵥ x) 2))]

theorem high_side (x : Axis) (n : x ⬝ᵥ x = 1) (r : (U.Q *ᵥ x) 0 = 0) :
    U.mid ≤ x ⬝ᵥ U.force *ᵥ x := by
  rw [U.value,r]
  have h := U.unit x n
  rw [r] at h
  linarith only [congrArg (fun t => U.mid*t) h,
    mul_le_mul_of_nonneg_right U.ordered (sq_nonneg ((U.Q *ᵥ x) 1))]

theorem low_side (x : Axis) (n : x ⬝ᵥ x = 1) (r : (U.Q *ᵥ x) 1 = 0) :
    x ⬝ᵥ U.force *ᵥ x ≤ U.mid := by
  rw [U.value,r]
  have h := U.unit x n
  rw [r] at h
  linarith only [congrArg (fun t => U.mid*t) h,
    mul_le_mul_of_nonneg_right U.rising (sq_nonneg ((U.Q *ᵥ x) 0))]

private theorem planar (M : Mat) : ∃ y : Axis, y ⬝ᵥ y = 1 ∧ y 0 = 0 ∧ (M *ᵥ y) 1 = 0 := by
  let a := M 1 1
  let b := M 1 2
  by_cases e : 0 < a^2 + b^2
  · let d := √(a^2+b^2)
    have p : 0 < d := sqrt_pos.mpr e
    have l : d^2 = a^2+b^2 := sq_sqrt e.le
    refine ⟨![0,-b/d,a/d],?_,rfl,?_⟩
    · simp [dotProduct,Fin.sum_univ_three]
      field_simp
      linarith only [l]
    · simp [mulVec,dotProduct,Fin.sum_univ_three]
      change a * (-b/d) + b * (a/d) = 0
      ring
  have v : M 1 2 = 0 := by change b = 0; nlinarith [sq_nonneg a]
  exact ⟨![0,0,1],by simp [dotProduct,Fin.sum_univ_three],rfl,
    by simp [mulVec,dotProduct,Fin.sum_univ_three,v]⟩

theorem directions :
    ∃ x : Axis, x ⬝ᵥ x = 1 ∧ (U.Q *ᵥ x) 0 = 0 ∧ (V.Q *ᵥ x) 1 = 0 := by
  obtain ⟨y,n,a,b⟩ := planar (V.Q * U.Qᵀ)
  refine ⟨U.Qᵀ *ᵥ y,?_,?_,?_⟩
  · rw [rotated_dot U.Qᵀ (by rw [transpose_transpose,mul_eq_one_comm.mp U.orthogonal]),n]
  · rw [mulVec_mulVec,U.orthogonal,one_mulVec,a]
  · rw [mulVec_mulVec,b]

theorem compare (x : Axis) (n : x ⬝ᵥ x = 1) :
    x ⬝ᵥ U.force *ᵥ x - x ⬝ᵥ V.force *ᵥ x ≤ ‖U.force-V.force‖ := by
  have w : (U.force-V.force).IsSymm := by rw [IsSymm,transpose_sub,U.symm.eq,V.symm.eq]
  have y := (abs_le.mp (rayleigh _ w x n)).2
  rwa [sub_mulVec,dotProduct_sub] at y

theorem directed : U.mid - V.mid ≤ ‖U.force-V.force‖ ∧
    U.high - V.high ≤ ‖U.force-V.force‖ := by
  constructor
  · obtain ⟨x,n,e,g⟩ := U.directions V
    exact (sub_le_sub (U.high_side x n e) (V.low_side x n g)).trans (U.compare V x n)
  · let x := U.Qᵀ *ᵥ ![0,1,0]
    have n : x ⬝ᵥ x = 1 := by
      rw [show x = _ from rfl,rotated_dot U.Qᵀ
        (by rw [transpose_transpose,mul_eq_one_comm.mp U.orthogonal])]
      simp [dotProduct,Fin.sum_univ_three]
    have v : x ⬝ᵥ U.force *ᵥ x = U.high := by
      rw [U.value]
      simp [x,mulVec_mulVec,U.orthogonal]
    exact (sub_le_sub v.ge (V.top x n)).trans (U.compare V x n)

theorem errors : |U.mid-V.mid| ≤ ‖U.force-V.force‖ ∧
    |U.q-V.q| * U.high ≤ 2*‖U.force-V.force‖ := by
  obtain ⟨a,b⟩ := U.directed V
  have c := V.directed U
  rw [norm_sub_rev] at c
  have m := abs_sub_le_iff.mpr ⟨a,c.1⟩
  have v := abs_sub_le_iff.mpr ⟨b,c.2⟩
  have p : 0 ≤ V.q := (div_pos V.positive V.high_pos).le
  have e : V.q ≤ 1 := (div_le_one V.high_pos).mpr V.ordered
  have eq : (U.q-V.q)*U.high = U.mid-V.mid - V.q*(U.high-V.high) := by
    rw [q,q,sub_mul,div_mul_cancel₀ _ U.high_pos.ne',mul_sub,div_mul_cancel₀ _ V.high_pos.ne']
    ring
  refine ⟨m,?_⟩
  rw [← abs_of_pos U.high_pos,← abs_mul,eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg p]
  linarith only [m,v,mul_le_of_le_one_left (abs_nonneg (U.high-V.high)) e]

end Axes
end
end Theory.EventGeometry.Spherical
