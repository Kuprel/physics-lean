import math.BMNWrapSplit
import math.BMNWrapIntegrals

/-!
# The integrated contribution of each virtual charge
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Real
variable {q r : ℝ}

theorem central_mass (hq : 0 < q) : Mass (middle q) (middleMass q) := by
  obtain ⟨a,b,c,d⟩ := poles hq
  have h := (((a.scale (top₁ q/joint q^4)).add (b.scale (top₂ q/joint q^3))).add
    (c.scale (top₃ q/joint q^2))).add (d.scale (top₄ q/joint q))
  apply h.congr (Eventually.of_forall fun _ => rfl)
  have u := link_pos q
  have v := link_pos (-q)
  simp only [middleMass,stair,joint_eq]
  field_simp
  unfold top₁ top₂ top₃ top₄ link
  ring

theorem side_formula (q : ℝ) :
    -5832*q/(depth q*link q^4) *
      ((side₁ q*depth (q+1)+3*(side₁ q*q^2+side₀ q))/(36*depth (q+1))) = sideMass q := by
  have u := link_pos q
  have v := depth_pos q
  have w := depth_pos (q+1)
  unfold sideMass tip stair
  field_simp
  unfold side₁ side₀ link depth
  ring

end
end Theory.PlaneWave.Wrapping
