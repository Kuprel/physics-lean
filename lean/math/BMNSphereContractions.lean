import math.BMNSphereMotion
import math.BMNString
import math.BMNSphereExpansion

/-!
# Quadratic and quartic contractions of the two rotating waves
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real
open scoped RealInnerProductSpace

def Pair.total (p : Pair) := p.a^2+p.b^2
def Pair.imbalance (p : Pair) := p.a^2-p.b^2
def Pair.pattern (p : Pair) (n : ℕ) (σ : ℝ) :=
  2*p.a*p.b*cos (2*(n:ℝ)*σ+(p.φ-p.ψ))

def contractions (S D X w k : ℝ) : Data :=
  ⟨(S+X)/w,w*(S+X),k^2/w*(S-X),k*D⟩

def moving (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :=
  data (field p w n t σ) (momentum p w n t σ) (gradient p w n t σ)

theorem waves {w : ℝ} (hw : 0 < w) (p : Pair) (n : ℕ) (t σ : ℝ) :
    moving p w n t σ =
      contractions p.total p.imbalance (p.pattern n σ) w n := by
  have e : p.left w n t σ - p.right w n t σ = 2*(n:ℝ)*σ+(p.φ-p.ψ) := by
    unfold Pair.left Pair.right
    ring
  have e' : p.right w n t σ - p.left w n t σ = -(2*(n:ℝ)*σ+(p.φ-p.ψ)) :=
    (neg_sub _ _).symm.trans (congrArg Neg.neg e)
  unfold moving data contractions field momentum gradient Pair.total Pair.imbalance Pair.pattern
  simp only [← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,along_dot,radial_dot,
    sub_self,cos_zero,e,e',cos_neg]
  have a := sqrt_pos.mpr hw
  congr 1 <;> field_simp <;> rw [sq_sqrt hw.le] <;> ring

theorem worldsheet_momentum {w : ℝ} (hw : 0 < w) (p : Pair) (n : ℕ) (t σ : ℝ) :
    (moving p w n t σ).c = n*p.imbalance := by rw [waves hw]; rfl

theorem oscillator {g : ℝ} (hg : 0 ≤ g) (n : ℕ) (S D X : ℝ) :
    quadraticPart (contractions S D X (frequency g n) n) g =
      frequency g n*S + X/frequency g n := by
  have h := frequency_pos hg n
  simp only [quadraticPart,contractions]
  field_simp
  linear_combination (X-S)*square_frequency hg n

theorem curvature_symbol {g : ℝ} (hg : 0 ≤ g) (n : ℕ) (S D X : ℝ) :
    let x := g*(n:ℝ)^2
    quartic (contractions S D X (frequency g n) n) g =
      x/(2*(1+x)) * (-(2+x)*S^2-S*X+X^2) + x/2*D^2 := by
  have h := frequency_pos hg n
  have b : 0 < 1+g*(n:ℝ)^2 := by positivity
  simp only [quartic,contractions]
  field_simp
  ring_nf
  simp only [show frequency g n^4 = (1+g*(n:ℝ)^2)^2 by rw [← square_frequency hg n]; ring,
    square_frequency hg n]
  ring

end
end Theory.PlaneWave.Sphere
