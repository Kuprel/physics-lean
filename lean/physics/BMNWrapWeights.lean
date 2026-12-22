import math.BMNWrapWeights
import physics.BMNWrapIntegrals
import physics.BMNWrapSplit

/-!
# The integrated contribution of each virtual charge
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Real
variable {q r : ℝ}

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
