import math.DropletThreeRoot

/-!
# Interpolation of arbitrary strictly increasing triples by two atoms

The spacings need not be equal. The gain is common at all three
starting exponents and is chosen along with the positive measure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {X Y Z x y v a b g : ℝ} {p q r m : ℕ}

theorem endpoint (d : 0 < x) (e : 0 < y) (u : x < 1) (j : 0 < a) (l : 0 < b)
    (h : X < Y) (t : g*((v*b+x*a)/(b+x*a)) = X) (f : g*((v*b+a)/(b+a)) = Y)
    (k : (1-y)*(b+x*a) = ((Z-Y)/(Y-X))*(1-x)*(y*b+a)) :
    g*((v*y*b+a)/(y*b+a)) = Z := by
  have i : g*((v*y*b+a)/(y*b+a))-Y = g*(1-v)*a*b*(1-y)/((b+a)*(y*b+a)) := by
    rw [← f]
    field_simp
    ring
  have o : Y-X = g*(1-v)*a*b*(1-x)/((b+a)*(b+x*a)) := by
    rw [← t,← f]
    field_simp
    ring
  have w : (1-y)*(b+x*a)*(Y-X) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [k]
    have n := sub_pos.mpr h
    field_simp
  have s : (g*((v*y*b+a)/(y*b+a))-Y)*(1-x)*(y*b+a) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [← w,i,o]
    field_simp
  have n := mul_right_cancel₀ (by positivity : y*b+a ≠ 0) s
  exact sub_left_inj.mp (mul_right_cancel₀ (sub_pos.mpr u).ne' n)

theorem interpolate (u : 0 < X) (h : X < Y) (t : Y < Z)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) :
    ∃ (A : ℕ → ℝ) (g : ℝ), Represents A ∧ 0 < g ∧
      g * (A (m+q) / A m) = X ∧
      g * (A (m+p+q) / A (m+p)) = Y ∧
      g * (A (m+p+r+q) / A (m+p+r)) = Z := by
  obtain ⟨z,a,b,j,k,l,w,c,o⟩ := two_weights u h (div_pos (sub_pos.mpr t) (sub_pos.mpr h)) d e f
  let g := Y*((b+a)/(z^q*b+a))
  have vg := u.trans h
  have pg : 0 < g := by unfold g; positivity
  have m₁ : g*((z^q*b+z^p*a)/(b+z^p*a)) = X := by
    unfold g
    unfold balance at c
    field_simp
    linarith only [c]
  have m₂ : g*((z^q*b+a)/(b+a)) = Y := by
    unfold g
    field_simp
  have m₃ := endpoint (pow_pos j p) (pow_pos j r) (pow_lt_one₀ j.le k d.ne') l w h m₁ m₂ o
  let A := fun n : ℕ => b*z^n + (z^(m+p)*a)*1^n
  have rep : Represents A :=
    (atom w j).add (atom (show 0 < z^(m+p)*a by positivity) one_pos)
  refine ⟨A,g,rep,pg,?_,?_,?_⟩
  · rw [← m₁]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  · rw [← m₂]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  rw [← m₃]
  simp only [A,one_pow,mul_one,pow_add]
  field_simp

end
end Theory.Droplet.MomentFit
