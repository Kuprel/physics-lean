import math.QuadraticSecant
import math.QuadraticReadout

/-!
# Isolating the two-pair level from a single rotating direction

Remove the value, the linear term and the known second-order vacuum
return. A second finite difference then converges in Hilbert norm to
the unnormalized two-pair preparation.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletMinor Filter Topology
open scoped InnerProductSpace

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {x : I → H} {f : Prep I → K} {t : ℂ} (m : Model t x f) (i : I)

def doubled (i : I) := single (twice i) 1

theorem bottom : tower i 0 = vac := by
  have w : (fun _ : Slots 0 => i) = vac.2 := by funext j; exact j.1.elim0
  rw [tower,w]
  rfl

theorem Model.first_rate (s : ℝ) :
    HasDerivAt (fun r => (m.rotation (doubled i)).U r (f vac))
      (-Complex.I • (m.rotation (doubled i)).U s (f (tower i 1))) s := by
  have a := m.differentiate (twice i) 1 (tower i 0)
  rw [rise,map_one,one_smul,one_smul,bottom] at a
  have e : annihilate t x (twice i) f vac = 0 := rfl
  rw [e,add_zero] at a
  simpa only [add_zero,map_smul] using! Stone.translate _ a s

theorem Model.second_rate :
    HasDerivAt (fun s => -Complex.I • (m.rotation (doubled i)).U s (f (tower i 1)))
      (-(f (tower i 2) + ⟪x i,x i⟫_ℂ^2 • f vac)) 0 := by
  have a := (m.differentiate (twice i) 1 (tower i (0+1))).const_smul (-Complex.I)
  rw [rise,fall,map_one,one_smul,one_smul,smul_smul,neg_mul_neg,Complex.I_mul_I,
    neg_one_smul,bottom,show PairRemoval.rate t (0+1) = 1 by simp [PairRemoval.rate],one_mul] at a
  exact a

def difference (G : ℂ) (r : ℝ) (y a b : K) : K :=
  (-2:ℝ) • ((r^2)⁻¹ • (y-a-r • (-Complex.I • b))) - G^2 • a

def Model.estimate (r : ℝ) :=
  difference ⟪x i,x i⟫_ℂ r ((m.rotation (doubled i)).U r (f vac)) (f vac) (f (tower i 1))

theorem Model.recover_two :
    Tendsto (fun k => m.estimate i (angle k)) atTop (𝓝 (f (tower i 2))) := by
  have h := ((second_limit (m.first_rate i) (m.second_rate i)).const_smul (-2:ℝ)).sub_const
    (⟪x i,x i⟫_ℂ^2 • f vac)
  rw [smul_smul,show (-2:ℝ)*2⁻¹ = -1 by norm_num,neg_one_smul,neg_neg,add_sub_cancel_right] at h
  simp only [secant,(m.rotation (doubled i)).zero] at h
  exact h

end
end Theory.QuadraticWords
