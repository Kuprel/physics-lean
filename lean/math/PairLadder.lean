import math.PairLabels
import math.ShiftBasis
import math.SqueezeRotation

/-!
# The vacuum ladder on the occupation space

Compute the coefficient vectors and verify the domain and spacing
conditions directly from the shift and the diagonal time evolution.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels Squeezing
variable {n : ℕ} (h : 2 ≤ n)

def config : ℕ → Counts n
  | 0 => 0
  | k+1 => next h (config k)

theorem pairs (k : ℕ) : config h k (pair h) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [config,next_count,ih]

theorem energy (k : ℕ) : charge (config h k) = 2*k := by
  induction k with
  | zero => exact map_zero _
  | succ k ih => rw [config,next_charge,ih,Nat.mul_succ]

def amplitude (k : ℕ) : ℂ := rate h (config h k)

theorem amplitude_sq (k : ℕ) :
    amplitude h k ^ 2 = 2 * (k+1:ℂ) * ((adjointDim n:ℂ) + 2*k) := by
  rw [amplitude,← Complex.ofReal_pow,rate,Real.sq_sqrt (step_pos h _).le,energy,pairs,step]
  push_cast
  ring

def coefficient : ℕ → ℂ
  | 0 => 1
  | k+1 => coefficient k * amplitude h k / (2 * (k+1:ℂ))

def towerLevel (k : ℕ) := coefficient h k • basis (config h k)

theorem tower_start : towerLevel h 0 = basis 0 := by rw [towerLevel,coefficient,config,one_smul]

theorem bottom : (towerLevel h 0,0) ∈ ((weights h).operator false).graph := by
  rw [tower_start]
  apply OccupationShift.Shift.kills
  rintro ⟨a,e⟩
  have f : next h a (pair h) = 0 := congrArg (fun b : Counts n => b (pair h)) e
  rw [next_count] at f
  omega

theorem top_step (k : ℕ) :
    (towerLevel h k,(2 * (k+1:ℂ)) • towerLevel h (k+1)) ∈ ((weights h).operator true).graph := by
  have nz : (k:ℂ)+1 ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr k.succ_ne_zero
  rw [towerLevel,towerLevel,coefficient,config,smul_smul,mul_div_cancel₀ _ (by simp [nz]),
    ← smul_smul]
  exact ((weights h).operator true).graph.smul_mem _ ((weights h).created (config h k))

theorem bottom_step (k : ℕ) :
    (towerLevel h (k+1),((adjointDim n:ℂ) + 2*k) • towerLevel h k) ∈
      ((weights h).operator false).graph := by
  have nz : (k:ℂ)+1 ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr k.succ_ne_zero
  have e : coefficient h (k+1) * amplitude h k =
      ((adjointDim n:ℂ) + 2*k) * coefficient h k := by
    rw [coefficient]
    field_simp
    linear_combination coefficient h k * amplitude_sq h k
  rw [towerLevel,towerLevel,config,smul_smul,← e,← smul_smul]
  exact ((weights h).operator false).graph.smul_mem _ ((weights h).destroyed (config h k))

theorem tower_ladder :
    Ladder ((weights h).operator true).graph ((weights h).operator false).graph
      (adjointDim n) (towerLevel h) :=
  ⟨(weights h).adjoints,by rw [tower_start]; exact BosonLevels.orthonormal.1 _,
    bottom h,top_step h,bottom_step h⟩

theorem tower_spacing : Spacing (towerFlow n) (towerLevel h) := by
  intro t k
  rw [towerLevel,towerFlow,map_smul,BosonLevels.on_basis charge (config h k) t,energy,
    Squeezing.rotation,← pow_mul,phase_pow,smul_comm]

end
end Theory.MatrixOscillator.PairMode
