import math.SchwingerApprox

/-!
# Full-sequence limit of the joint Schwinger distributions

The tensor approximation and the growth estimate apply before the
cutoffs are removed. They also control tests pulled back by a common
Euclidean motion and a permutation of the field positions.
-/
namespace Theory.SchwingerFunctions
open Finset Filter Topology
open BulkDistribution (Plane Test)

open GreenLimit (Rotation)
open PowerClustering (gauss)
open FreeKernel (act pull)
open SchwingerGrowth SchwingerApprox
open scoped SchwartzMap
noncomputable section
variable {k : ℕ} {t : ℝ}

structure Frame (k : ℕ) where
  R : Rotation
  a : Plane
  σ : Equiv.Perm (Fin k)

def origin (k : ℕ) : Frame k := ⟨PatchLimit.identity,0,Equiv.refl _⟩

def move (T : Frame k) (x : Points k) : Points k := fun i => act T.R (x (T.σ i) - T.a)

theorem origin_apply (x : Points k) : move (origin k) x = x := by
  funext i
  change x i - 0 = x i
  rw [sub_zero]

def cost (T : Frame k) := 1 + ‖T.a‖ + ‖(act T.R).symm.toContinuousLinearMap‖

theorem cost_pos (T : Frame k) : 0 < cost T := by unfold cost; positivity

theorem distortion (T : Frame k) (x : Points k) : 1+‖x‖ ≤ cost T * (1+‖move T x‖) := by
  let B := (act T.R).symm.toContinuousLinearMap
  have a : ‖x‖ ≤ ‖B‖ * ‖move T x‖ + ‖T.a‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    obtain ⟨j,rfl⟩ := T.σ.surjective i
    have e : B (move T x j) + T.a = x (T.σ j) := by
      change (act T.R).symm (act T.R _) + _ = _
      rw [ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]
    rw [← e]
    exact (norm_add_le _ _).trans (add_le_add_left ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))) _)
  unfold cost
  change _ ≤ (1+‖T.a‖+‖B‖) * _
  linarith only [a,norm_nonneg B,norm_nonneg (move T x),mul_nonneg (norm_nonneg T.a)
    (norm_nonneg (move T x))]

theorem add (n : ℕ) (F G : Points k → ℝ) :
    sample t n (fun x => F x + G x) = sample t n F + sample t n G := by
  simp only [sample,mul_add,add_mul,sum_add_distrib]

theorem scale (n : ℕ) (a : ℝ) (F : Points k → ℝ) :
    sample t n (fun x => a * F x) = a * sample t n F := by
  rw [sample,sample,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def apply (t : ℝ) (F : Points k → ℝ) (T : Frame k) (n : ℕ) := sample t n (F ∘ move T)

def price (T : Frame k) := cost T ^ (4*k) * gauss 512 k

theorem price_nn (T : Frame k) : 0 ≤ price T :=
  mul_nonneg (pow_nonneg (cost_pos _).le _) (PowerClustering.gpos (by norm_num) _)

def value (t : ℝ) (F : Points k → ℝ) := limUnder atTop (fun n => sample t n F)

theorem at_origin (t : ℝ) (F : Points k → ℝ) :
    apply t F (origin k) = fun n => sample t n F := by
  funext n
  rw [apply,show move (origin k) = id from funext origin_apply,Function.comp_id]

end
end Theory.SchwingerFunctions
