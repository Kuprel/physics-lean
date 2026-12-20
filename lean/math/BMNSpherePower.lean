import math.BMNSphereConstraints

/-!
# The finite excitation energy before expanding in inverse charge
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {D : Data} {g z : ℝ}

/-- Regular numerator after removing the leading rest energy. -/
def excess (D : Data) (g z : ℝ) :=
  D.u/(1-z*D.u/4)^2 + D.v * scale (z*D.u)^2 +
    g*(z*azimuth (z*D.u)*D.c^2 + spatial (z*D.u)*D.w)

theorem ratio (D : Data) (g z : ℝ) (a : z*D.u < 4) :
    ratioSq D g z = 1 + z * excess D g z := by
  have h : 0 < 1-z*D.u/4 := by linarith
  have part : 1/azimuth (z*D.u) = 1 + z*(D.u/(1-z*D.u/4)^2) := by
    rw [azimuth,radius,one_div,← inv_pow,inv_div,div_pow,
      ← mul_div_assoc,← sub_eq_iff_eq_add',eq_div_iff (pow_ne_zero _ h.ne')]
    rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ h.ne')]
    unfold scale
    ring
  rw [ratioSq,part,excess,show z*D.v/spatial (z*D.u) = z*D.v*scale (z*D.u)^2 by
    rw [spatial,one_div,div_inv_eq_mul]]
  ring

def energy (D : Data) (g z : ℝ) :=
  excess D g z / (√(1+z*excess D g z)+1)

def quadraticPart (D : Data) (g : ℝ) := (D.u + D.v + g*D.w)/2

def quartic (D : Data) (g : ℝ) := D.u^2/8 - g*D.u*D.w/2 -
  (D.v+g*D.w)^2/8 + g*D.c^2/2

theorem at_zero (D : Data) (g : ℝ) : energy D g 0 = quadraticPart D g := by
  norm_num [energy,quadraticPart,excess,spatial,scale]

theorem realizable (D : Data) (a : D.u < 4) (v : 0 ≤ D.v) (w : 0 ≤ D.w)
    {J lam : ℝ} (hJ : 0 < J) (hl : 0 ≤ lam) :
    ∃ d E, Constraints D J lam d E := by
  let d := -(D.c/J)
  let e := J^2/azimuth D.u + D.v/spatial D.u +
    lam*(azimuth D.u*d^2 + spatial D.u*D.w)
  have hz : 0 ≤ e := by
    unfold e spatial azimuth
    positivity
  refine ⟨d,√e,a,sqrt_nonneg _,?_,sq_sqrt hz⟩
  unfold d
  field_simp
  ring

theorem physical_value {J d E : ℝ} (hJ : 0 < J)
    (c : Constraints (D.rescale (1/J)) J (g*J^2) d E) :
    E-J = energy D g (1/J) := by
  obtain ⟨h,e⟩ := (reduced hJ c).2
  rw [ratio _ _ _ c.patch] at h e
  have a : 0 < E/J + 1 := by have := c.future; positivity
  rw [energy,← h,eq_div_iff a.ne']
  field_simp at e ⊢
  linear_combination e

end
end Theory.PlaneWave.Sphere
