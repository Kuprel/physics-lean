import math.BMNThreeSkew
import math.BMNThreeCoordinates
import math.BMNThreeBalance

/-!
# Third-order schemes with a continuous higher-order matrix remainder
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix
variable {J : ℕ} {u : Line J}

/-- The coefficient parameter is 0 for the symmetric density and 1 for
Sieg's direct result. Only the higher-order term is allowed to vary with t. -/
structure Model (J : ℕ) where
  scheme : ℝ
  higher : ℝ → Operator J
  cont : Continuous higher
  keep : ∀ t u, EvenLine u → EvenLine (higher t *ᵥ u)

def truncated (J : ℕ) (r : ℝ) : Model J where
  scheme := r
  higher := fun _ => 0
  cont := continuous_const
  keep := by
    intro t u _
    rw [zero_mulVec]
    intro p _
    simp [read]

theorem even_sub {v : Line J} (hu : EvenLine u) (hv : EvenLine v) : EvenLine (u-v) := by
  intro p hp
  rw [read_sub,read_sub,hu p hp,hv p hp]

namespace Model

variable (H : Model J)

def cubicMatrix := third J + H.scheme • skew J

def regular (t : ℝ) := first J + t • second J + t^2 • H.cubicMatrix + t^3 • H.higher t

def total (t : ℝ) := t • H.regular t

def Occurs (g b : ℝ) := OnLine (H.total (factor J*g)) b

theorem regular_cont : Continuous H.regular := by
  have := H.cont
  unfold regular
  fun_prop

theorem regular_even (hu : EvenLine u) (t : ℝ) : EvenLine (H.regular t *ᵥ u) := by
  have a : EvenLine (second J *ᵥ u) := by
    rw [second,add_mulVec,smul_mulVec,smul_mulVec]
    exact ((hu.jump 1).smul _).add ((hu.jump 2).smul _)
  simp only [regular,cubicMatrix,add_mulVec,smul_mulVec]
  exact (((first_even hu).add (a.smul _)).add
    (((third_even hu).add ((skew_even u).smul _)).smul _)).add ((H.keep _ u hu).smul _)

theorem total_even (hu : EvenLine u) (t : ℝ) : EvenLine (H.total t *ᵥ u) := by
  rw [total,smul_mulVec]
  exact (H.regular_even hu t).smul _

def adjust (x : ℝ) :=
  secondCorrection J x - (H.scheme/2) • (outer J 1 *ᵥ standing J x)

theorem adjust_even (x : ℝ) : EvenLine (H.adjust x) := by
  rw [adjust,outer_apply]
  exact even_sub (secondCorrection_even J x) (((wall_even _ _).smul _).smul _)

theorem adjust_eq (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    first J *ᵥ H.adjust x + second J *ᵥ correction J x + H.cubicMatrix *ᵥ standing J x =
      eigen x • H.adjust x + shift J x • correction J x + liftEnergy J x • standing J x := by
  dsimp only
  have m := balance hJ n
  dsimp only at m
  rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at m
  rw [adjust,cubicMatrix,mulVec_sub,mulVec_smul,add_mulVec,smul_mulVec,
    commutator hJ,length_eigen hJ,mulVec_smul,m]
  module

end Model

end
end Theory.PlaneWave.ThreeLoop
