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

theorem side_mass (hr : 0 < r) (e : (q+1)^2 = r^2) :
    Mass (side q) ((q+1)/r*sideMass q) := by
  have h := (box_linear hr (side₁ q) (side₁ q*q^2+side₀ q)).scale
    (-5832*q*(q+1)/(depth q*link q^4))
  apply h.congr
  · apply Eventually.of_forall
    intro x
    rw [side,sideNum,show box (q+1) x = box r x by simp only [box,depth,e]]
    ring
  rw [← side_formula,show depth (q+1) = depth r by rw [depth,depth,e]]
  ring

theorem plus_mass (hq : 0 < q) : Mass (side q) (sideMass q) := by
  have h : 0 < q+1 := by positivity
  simpa only [div_self h.ne',one_mul] using side_mass h (rfl : (q+1)^2 = _)

theorem minus_mass (hq : 1 ≤ q) : Mass (side (-q)) (-sideMass (-q)) := by
  rcases hq.eq_or_lt with h|h
  · subst q
    have e : side (-1) = (fun _ => 0) := by
      funext x
      simp [side,sideNum]
    rw [e]
    norm_num [Mass,sideMass,stair,link,tip,depth]
  have p := sub_pos.mpr h
  have k := side_mass (q := -q) p (by ring)
  rw [show (-q+1)/(q-1) = -1 by field_simp; ring,neg_one_mul] at k
  exact k

theorem single_charge (hq : 1 ≤ q) :
    Mass (mirror q) (middleMass q + sideMass q - sideMass (-q)) := by
  have s := zero_lt_one.trans_le hq
  have v := ((central_mass s).add (plus_mass s)).add (minus_mass hq)
  exact v.congr ((partial_fractions s).mono fun _ h => h.symm) (by ring)

end
end Theory.PlaneWave.Wrapping
