import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

/-!
# How a Hamiltonian mismatch affects real-time evolution
-/
namespace Theory.PlaneWave.Dynamics
noncomputable section
set_option autoImplicit false

open NormedSpace CStarRing
variable {E : Type*} [CStarAlgebra E] {a b : E}

def run (a : E) (t : ℝ) := exp (t • a)

@[simp] theorem run_zero (a : E) : run a 0 = 1 := by simp [run]

theorem run_unitary (ha : star a = -a) (t : ℝ) : run a t ∈ unitary E := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ E
  exact exp_mem_unitary_of_mem_skewAdjoint (by rw [skewAdjoint.mem_iff]; simp [ha])

theorem run_star (ha : star a = -a) (t : ℝ) : star (run a t) = run (-a) t := by
  simp [run,star_exp,ha]

theorem mixed_deriv (a b W : E) (t : ℝ) :
    HasDerivAt (fun s => run a s * W * run (-b) s)
      (run a t * (a * W - W * b) * run (-b) t) t := by
  refine (((hasDerivAt_exp_smul_const a t).mul_const W).fun_mul
    (hasDerivAt_exp_smul_const' (-b) t)).congr_deriv ?_
  unfold run
  noncomm_ring

theorem compare_run (ha : star a = -a) (hb : star b = -b) (W : E) (t : ℝ) :
    ‖run a t * W - W * run b t‖ ≤ |t| * ‖a * W - W * b‖ := by
  have k : star (-b) = - -b := by simp [hb]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => run a s * W * run (-b) s)
    (f' := fun s => run a s * (a * W - W * b) * run (-b) s)
    (C := ‖a * W - W * b‖) (fun s _ => (mixed_deriv a b W s).hasDerivWithinAt)
    (fun s _ => by rw [norm_mul_mem_unitary _ (run_unitary k s),
      norm_mem_unitary_mul _ (run_unitary ha s)])
    (Set.mem_univ 0) (Set.mem_univ t)
  rw [run_zero,run_zero,one_mul,mul_one,sub_zero,Real.norm_eq_abs,mul_comm] at h
  rw [← norm_mul_mem_unitary _ (run_unitary k t),sub_mul,mul_assoc W,
    ← run_star hb,(Unitary.mem_iff.mp (run_unitary hb t)).2,mul_one,run_star hb]
  exact h

def evolution (A : E) := run (-Complex.I • A)

theorem generator_star (ha : star a = a) :
    star (-Complex.I • a) = -(-Complex.I • a) := by
  simp [star_smul,ha]

theorem evolution_unitary (ha : star a = a) (t : ℝ) :
    evolution a t ∈ unitary E := run_unitary (generator_star ha) t

theorem time_bound (ha : star a = a) (hb : star b = b) {W : E}
    (hW : W ∈ unitary E) (t : ℝ) :
    ‖star W * evolution a t * W - evolution b t‖ ≤ |t| * ‖star W * a * W - b‖ := by
  have h := compare_run (generator_star ha) (generator_star hb) W t
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul] at h
  rw [← norm_mem_unitary_mul _ hW,← norm_mem_unitary_mul (star W * a * W - b) hW,
    mul_sub,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    (Unitary.mem_iff.mp hW).2,one_mul,one_mul]
  exact h

end
end Theory.PlaneWave.Dynamics
