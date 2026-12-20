import math.ConicalMetric

/-!
# Energy from large spheres

Use the Brown–York prescription on static slices with the m = e = 0
geometry as reference. The spheres agree intrinsically. Their expansion
is the logarithmic area derivative along the outward unit normal. The
redshift weights the energy by the static time generator. We prove the
limit from the surface expression for either sign of m.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology

def expansion (L m e r : ℝ) :=
  √(lapse L m e r/r)*deriv (area L m e) r/area L m e r

def sphereEnergy (L G m e r : ℝ) :=
  √(r*lapse L m e r)*area L m e r*(expansion L 0 0 r-expansion L m e r)/(8*π*G)

def mass (L G m e : ℝ) := limUnder atTop (sphereEnergy L G m e)

variable {L G m e r : ℝ}

theorem outward (hr : 0 < r) (hf : 0 < lapse L m e r) (θ : ℝ) :
    let w := √(lapse L m e r/r)
    interval L m e r θ (0+w/lapse L m e r) w 0 0 = 1 ∧
    -interval L m e r θ 1 0 0 0 = r*lapse L m e r := by
  intro w
  constructor
  · rw [static hf.ne',show w^2 = lapse L m e r/r from sq_sqrt (by positivity)]
    field_simp
    ring
  rw [line]
  ring

theorem expansion_eq (hL : 0 < L) (hr : 0 < r) (m e : ℝ) :
    expansion L m e r = √(lapse L m e r/r)/r := by
  have := positive_scale hL
  have eq : area L m e =ᶠ[𝓝 r] fun x => 4*π*sectionScale L*x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact surface hL hx m e
  have d := (hasDerivAt_id' r).const_mul (4*π*sectionScale L)
  rw [expansion,surface hL hr,eq.deriv_eq,d.deriv]
  field_simp

def shift (m e r : ℝ) := m-(e*r⁻¹)^2
def relative (L m e r : ℝ) := 1 - shift m e r * L^2*(r⁻¹)^2

theorem ratio (hr : 0 < r) (hL : 0 < L) (m e : ℝ) :
    lapse L m e r = lapse L 0 0 r * relative L m e r := by
  unfold lapse profile relative shift
  field_simp
  ring

theorem ratio_limit (L m e : ℝ) :
    Tendsto (relative L m e) atTop (𝓝 1) := by
  have a := tendsto_inv_atTop_zero (𝕜 := ℝ)
  simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using! (((((a.const_mul e).pow 2).const_sub m).mul_const
    (L^2)).mul (a.pow 2)).const_sub 1

theorem surface_energy (hL : 0 < L) (hr : 0 < r) (hz : 0 < relative L m e r) (G : ℝ) :
    sphereEnergy L G m e r =
      sectionScale L/(2*G) * shift m e r * (√(relative L m e r)/(1+√(relative L m e r))) := by
  have f0 : 0 < lapse L 0 0 r := by
    simp [lapse,profile]
    positivity
  let z := √(relative L m e r)
  have hn : 0 < z := Real.sqrt_pos.mpr hz
  have z2 : z^2 = relative L m e r := sq_sqrt hz.le
  have d : lapse L 0 0 r*(1-z)*(1+z) = shift m e r := by
    rw [mul_assoc,mul_comm (1-z),←sq_sub_sq,one_pow,z2]
    simp only [relative,lapse,profile]
    field_simp
    ring
  have k : √(r*lapse L m e r)*(√(lapse L 0 0 r/r)-√(lapse L m e r/r)) =
      shift m e r * (z/(1+z)) := by
    rw [ratio hr hL m e,mul_div_right_comm]
    rw [←mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ r*lapse L 0 0 r),
      Real.sqrt_mul (by positivity : 0 ≤ lapse L 0 0 r/r)]
    change √(r*lapse L 0 0 r)*z*(√(lapse L 0 0 r/r)-√(lapse L 0 0 r/r)*z) = _
    have e0 : √(r*lapse L 0 0 r) * √(lapse L 0 0 r/r) = lapse L 0 0 r := by
      rw [← Real.sqrt_mul (by positivity),show r*lapse L 0 0 r*(lapse L 0 0 r/r) =
        (lapse L 0 0 r)^2 by field_simp,Real.sqrt_sq f0.le]
    rw [←d,mul_assoc _ (1+z),mul_div_cancel₀ _ (by positivity : 1+z ≠ 0)]
    linear_combination (1-z)*z*e0
  rw [sphereEnergy,surface hL hr,expansion_eq hL hr,expansion_eq hL hr]
  calc
    _ = sectionScale L/(2*G) *
        (√(r*lapse L m e r)*(√(lapse L 0 0 r/r)-√(lapse L m e r/r))) := by
      field_simp
      ring
    _ = _ := by rw [k,mul_assoc]

theorem energy_limit (hL : 0 < L) (G m e : ℝ) :
    Tendsto (sphereEnergy L G m e) atTop (𝓝 (sectionScale L*m/(4*G))) := by
  have a := (ratio_limit L m e).sqrt
  have b : Tendsto (shift m e) atTop (𝓝 m) := by
    simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using! (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul e).pow 2).const_sub m
  have z := (b.const_mul (sectionScale L/(2*G))).mul
    (a.div (a.const_add 1) (by positivity))
  rw [Real.sqrt_one,show sectionScale L/(2*G)*m*(1/(1+1)) = sectionScale L*m/(4*G) by ring] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0,(ratio_limit L m e).eventually
    (lt_mem_nhds zero_lt_one)] with x hx hz
  exact (surface_energy hL hx hz G).symm

theorem mass_eq (hL : 0 < L) (G m e : ℝ) :
    mass L G m e = sectionScale L*m/(4*G) := (energy_limit hL G m e).limUnder_eq

end
end Theory.ThermalSphere
