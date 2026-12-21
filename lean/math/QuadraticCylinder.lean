import math.QuadraticRank
import math.QuadraticBlind
import math.CylinderPulses

/-!
# A sharp component threshold on the free cylinder

The scalar experiment can recover the rank. A fixed change of packet
phase preserves all one-component readings, but changes the full kernel.
Two components detect the change. These are comparisons at fixed source
labels, without allowing a compensating change of the measured profiles.
-/
namespace Theory.Cylinder.Singlet
noncomputable section
set_option autoImplicit false
open QuadraticWords EventGeometry.Feedback
open scoped InnerProductSpace

variable {N M : ℕ} (a : 2 ≤ N) (b : 2 ≤ M)

theorem ground_ne : Singlet.field (ground 1) ≠ 0 := by
  intro h
  have d := ground_unit 1
  rw [h,inner_zero_left] at d
  exact zero_ne_one d

set_option maxHeartbeats 600000 in
theorem source_rank :
    (∀ J : QuadraticWords.Pulse Point, J.n ≤ 2 →
      (leftModel (positive a) Singlet.field).response stationary J =
      (rightModel (positive b) Singlet.field).response stationary J) ↔ N = M := by
  exact (two_ranks a b stationary stationary ground_ne).trans
    ⟨And.left,fun e => ⟨e,fun _ _ => rfl⟩⟩

def rephase : Phase Point where
  val i := phase (-(2*Real.pi*i.2.z.re))
  unit _ := phase_pair _

theorem rephase_fixed : rephase.fixed shift := fun _ _ => rfl

def halfway : Point := (0,⟨(1:ℂ)/2,by norm_num,1⟩)

theorem opposite :
    ⟪rephase.relabel Singlet.field (ground 1),rephase.relabel Singlet.field halfway⟫_ℂ =
      -⟪Singlet.field (ground 1),Singlet.field halfway⟫_ℂ := by
  have d : rephase.val (ground 1) = 1 := by simp [rephase,ground,phase]
  have k : rephase.val halfway = -1 := by
    have v : -(2*Real.pi*halfway.2.z.re) = -Real.pi := by
      norm_num [halfway]
      ring
    change phase (-(2*Real.pi*halfway.2.z.re)) = _
    rw [v,phase,Complex.ofReal_neg,neg_neg,Complex.exp_pi_mul_I]
  rw [Phase.relabel,Phase.relabel,d,k,one_smul,neg_one_smul,inner_neg_right]

def original := (leftModel (positive a) Singlet.field).response stationary

def altered := (rightModel (positive a) (rephase.relabel Singlet.field)).response
  (rephase.stationary rephase_fixed stationary)

set_option maxHeartbeats 600000 in
theorem one_component (J : QuadraticWords.Pulse Point) (w : J.n ≤ 1) :
    original a J = altered a J :=
  rephase.invisible (leftModel (positive a) Singlet.field) stationary rephase_fixed J
    (rightModel (positive a) (rephase.relabel Singlet.field)) w

set_option maxHeartbeats 600000 in
theorem two_components :
    ∃ J : QuadraticWords.Pulse Point, J.n = 2 ∧ original a J ≠ altered a J := by
  by_contra! h
  have e : ∀ J : QuadraticWords.Pulse Point, J.n ≤ 2 → original a J = altered a J := by
    intro J v
    rcases Nat.eq_or_lt_of_le v with r|r
    · exact h J r
    exact one_component a J (by omega)
  have q := ((two_ranks a a stationary (rephase.stationary rephase_fixed stationary)
    ground_ne).mp e).2 (ground 1) halfway
  rw [opposite] at q
  apply nonzero (ground 1) halfway
  linear_combination q / 2

end
end Theory.Cylinder.Singlet
