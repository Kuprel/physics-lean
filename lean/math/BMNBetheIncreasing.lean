import math.BMNBetheDeriv

/-!
# A strictly increasing equation on the entire physical momentum interval
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set

def barePart (J : ℕ) (g x : ℝ) := (2*x-aspect J g x)/cos x

def fullPart (J : ℕ) (g x : ℝ) :=
  aspect J g x/cos x - 2*(freq J g x/sin x)*lengthLog J g x

/-- The residual divided by cos x, written as a convex combination. -/
def test (J n : ℕ) (g d x : ℝ) :=
  (J*x-phaseSize n)/cos x + (1-d)*barePart J g x + d*fullPart J g x

variable {x g d : ℝ} {J n : ℕ}

theorem length_eq (J : ℕ) (g : ℝ) (hx : x ∈ Ioo 0 (π/2)) :
    lengthLog J g x = log (axis x (freq J g x)) := by
  rw [axis,log_div (cos_pos_of_mem_Ioo (in_strip hx)).ne' (cos_alpha _ _).ne']
  rfl

theorem test_eq (J n : ℕ) (d : ℝ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    test J n g d x = residual J n g d x / cos x := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have s := positive_sin hx
  rw [test,barePart,fullPart,length_eq _ _ hx,aspect,residual_eq _ _ d hg hx,
    closed_form hx (freq_pos J hg x),rapidity]
  field_simp
  ring

theorem div_cos_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a x) (hc : 0 < cos x) :
    HasDerivAt (fun y => f y/cos y) ((a + tan x*f x)/cos x) x := by
  convert! hf.fun_div (hasDerivAt_cos x) hc.ne' using 1
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem bare_part_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (barePart J g) (bareSlope x (freq J g x)/cos x) x := by
  have a := div_cos_deriv (((hasDerivAt_id' x).const_mul 2).sub (aspect_deriv J hg hx))
    (cos_pos_of_mem_Ioo (in_strip hx))
  rw [mul_one] at a
  exact a

theorem full_part_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (fullPart J g) (fullSlope x (freq J g x)/cos x) x := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have s := positive_sin hx
  have p := freq_pos J hg x
  have k := div_cos_deriv (aspect_deriv J hg hx) c
  have l := ((freq_div_sin_deriv J hg hx).const_mul 2).mul (length_deriv J hg hx)
  convert! k.sub l using 1
  rw [fullSlope,aspect,length_eq _ _ hx,tan_eq_sin_div_cos]
  field_simp
  ring

theorem test_deriv (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1)
    (hx : x ∈ Ioo 0 (π/2)) :
    ∃ u > 0, HasDerivAt (test J n g d) u x := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have k := div_cos_deriv (((hasDerivAt_id' x).const_mul (J:ℝ)).sub_const (phaseSize n)) c
  rw [mul_one] at k
  have z := (k.add ((bare_part_deriv J hg hx).const_mul (1-d))).add
    ((full_part_deriv J hg hx).const_mul d)
  refine ⟨_,?_,z⟩
  have w := freq_ge J hg x
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (div_pos (free_slope hx hn h) c)
      (mul_nonneg (sub_nonneg.mpr hd.2) (div_nonneg (zero_le_one.trans (bare_slope hx w)) c.le)))
    (mul_nonneg hd.1 (div_nonneg (full_slope hx w) c.le))

theorem increasing (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    StrictMonoOn (test J n g d) (Ioo 0 (π/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro x hx
    obtain ⟨_,_,k⟩ := test_deriv hn h hg hd hx
    exact k.continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨u,p,k⟩ := test_deriv hn h hg hd (interior_subset hx)
  exact k.deriv.symm ▸ p

end
end Theory.PlaneWave.Bethe
