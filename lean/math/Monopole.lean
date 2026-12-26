import math.DeRhamFlux

/-!
# A closed magnetic field with no global vector potential

The inverse-square radial field on punctured three-space has flux
4π through the unit sphere. No volume integral through the singularity
is used.
-/
namespace Theory.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff

set_option maxHeartbeats 350000

abbrev Space := Fin 3 → ℝ

def coord (i : Fin 3) : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i

def area (i j : Fin 3) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (coord i).smulRight (coord j) - (coord j).smulRight (coord i)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
def triple : Space →L[ℝ] Space →L[ℝ] Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x 0 • area 1 2 + x 1 • area 2 0 + x 2 • area 0 1
    map_add' := by intros; ext u v; simp; ring
    map_smul' := by intros; ext u v; simp; ring }

theorem determinant (x u v : Space) :
    triple x u v = x 0 * (u 1 * v 2 - u 2 * v 1) + x 1 * (u 2 * v 0 - u 0 * v 2) +
      x 2 * (u 0 * v 1 - u 1 * v 0) := by
  simp [triple,area,coord]

def dot (x u : Space) := x 0 * u 0 + x 1 * u 1 + x 2 * u 2
def radiusSq (x : Space) := x 0^2 + x 1^2 + x 2^2
def punctured := {x : Space | 0 < radiusSq x}

def factor (r : ℝ) := (√r)⁻¹ ^ 3
def monopole (x : Space) := factor (radiusSq x) • triple x

theorem radius_smooth : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop

theorem open_punctured : IsOpen punctured :=
  isOpen_lt continuous_const radius_smooth.continuous

theorem radius_diff (x u : Space) :
    fderiv ℝ radiusSq x u = 2 * dot x u := by
  have h := (((coord 0).hasFDerivAt (x := x)).pow 2).add
    (((coord 1).hasFDerivAt (x := x)).pow 2)
  have he : HasFDerivAt radiusSq _ x := h.add (((coord 2).hasFDerivAt (x := x)).pow 2)
  rw [he.fderiv]
  simp [coord,dot]
  ring

theorem factor_diff {r : ℝ} (hr : 0 < r) :
    HasDerivAt factor (-3 * factor r / (2*r)) r := by
  have hp := sqrt_pos.mpr hr
  have h := (((hasDerivAt_id' r).sqrt hr.ne').inv hp.ne').pow 3
  convert h using 1 <;> try rfl
  simp only [factor, Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  nlinarith [sq_sqrt hr.le]


section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem weighted_smooth {f : B → ℝ} {x : B} (hf : ContDiffAt ℝ ∞ f x)
    (L : B →L[ℝ] C) :
    ContDiffAt ℝ ∞ (fun y => f y • L y) x :=
  hf.smul L.contDiff.contDiffAt

theorem weighted_diff {f : B → ℝ} {x : B} {f' : B →L[ℝ] ℝ} (hf : HasFDerivAt f f' x)
    (L : B →L[ℝ] C) (u : B) :
    fderiv ℝ (fun y => f y • L y) x u =
      f x • L u + f' u • L x := by
  have h := hf.smul (L.hasFDerivAt (x := x))
  rw [show (fun y => f y • L y) = f • (fun y => L y) from rfl, h.fderiv]
  simp
end

theorem field_diff (x : Space) (hx : x ∈ punctured) (u v w : Space) :
    fderiv ℝ monopole x u v w =
      factor (radiusSq x) * triple u v w -
        3 * factor (radiusSq x) / radiusSq x * dot x u * triple x v w := by
  have hs := (factor_diff (r := radiusSq x) hx).comp_hasFDerivAt x
    ((radius_smooth.differentiable (by simp) x).hasFDerivAt)
  have he := weighted_diff (C := Space →L[ℝ] Space →L[ℝ] ℝ) hs triple u
  change fderiv ℝ monopole x u = _ at he
  rw [he]
  simp [radius_diff]
  ring

theorem radial_identity (x u v w : Space) :
    dot x u * triple x w v - dot x v * triple x w u - dot x w * triple x u v =
      -radiusSq x * triple u v w := by
  simp only [determinant,dot,radiusSq]
  ring

theorem monopole_closed : Closed punctured monopole := by
  constructor
  · intro x hx
    have h : 0 < radiusSq x := hx
    have hc := ((radius_smooth.contDiffAt.sqrt h.ne').inv (sqrt_pos.mpr h).ne').pow 3
    exact (weighted_smooth (C := Space →L[ℝ] Space →L[ℝ] ℝ) hc triple).contDiffWithinAt
  · intro x _ u v
    simp [monopole,determinant]
    ring
  · intro x hx u v w
    rw [field_diff x hx,field_diff x hx,field_diff x hx]
    have ha : triple u w v = -triple u v w := by simp only [determinant]; ring
    have hb : triple v w u = triple u v w := by simp only [determinant]; ring
    have hc : triple w u v = triple u v w := by simp only [determinant]; ring
    rw [ha,hb,hc]
    have hn : radiusSq x ≠ 0 := (show 0 < radiusSq x from hx).ne'
    field_simp
    linear_combination -3 * factor (radiusSq x) * radial_identity x u v w


end
end Theory.MaxwellPotential

/-!
# The polar parametrization of the unit sphere
-/
namespace Theory.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff

def sphere : Surface (Fin 3 → ℝ) where
  pos p := ![sin p.1 * cos p.2, sin p.1 * sin p.2, cos p.1]
  lat p := ![cos p.1 * cos p.2, cos p.1 * sin p.2, -sin p.1]
  lon p := ![-sin p.1 * sin p.2, sin p.1 * cos p.2, 0]
  mixed p := ![-cos p.1 * sin p.2, cos p.1 * cos p.2, 0]
  cp := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  cs := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  ct := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  cm := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  ds x y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp
    · exact (hasDerivAt_sin x).mul_const _
    · exact (hasDerivAt_sin x).mul_const _
    · exact hasDerivAt_cos x
  dt x y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp
    · simpa using (hasDerivAt_cos y).const_mul (sin x)
    · exact (hasDerivAt_sin y).const_mul _
    · exact hasDerivAt_const _ _
  dst x y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp
    · exact ((hasDerivAt_sin x).mul_const (sin y)).neg
    · exact (hasDerivAt_sin x).mul_const _
    · exact hasDerivAt_const _ _
  dts x y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp
    · simpa using (hasDerivAt_cos y).const_mul (cos x)
    · exact (hasDerivAt_sin y).const_mul _
    · exact hasDerivAt_const _ _
  poles y := by constructor <;> ext i <;> fin_cases i <;> simp
  seam x := by simp


theorem sphere_radius (p : Plane) : radiusSq (sphere.pos p) = 1 := by
  calc
    _ = sin p.1 ^ 2 * (sin p.2 ^ 2 + cos p.2 ^ 2) + cos p.1 ^ 2 := by
      simp [sphere,radiusSq,-sin_sq_add_cos_sq]
      ring
    _ = _ := by rw [sin_sq_add_cos_sq,mul_one,sin_sq_add_cos_sq]

theorem sphere_inside : MapsTo sphere.pos rectangle punctured :=
  fun p _ => show 0 < radiusSq (sphere.pos p) by rw [sphere_radius]; exact zero_lt_one

theorem sphere_density (p : Plane) :
    monopole (sphere.pos p) (sphere.lat p) (sphere.lon p) = sin p.1 := by
  rw [monopole,sphere_radius]
  have h : factor 1 = 1 := by simp [factor]
  rw [h,one_smul,determinant]
  calc
    _ = sin p.1 * (sin p.1 ^ 2 + cos p.1 ^ 2) * (sin p.2 ^ 2 + cos p.2 ^ 2) := by
      simp [sphere,-sin_sq_add_cos_sq]
      ring
    _ = _ := by rw [sin_sq_add_cos_sq,sin_sq_add_cos_sq,mul_one,mul_one]

theorem magnetic_flux : flux monopole sphere = 4 * π := by
  simp only [flux,sphere_density]
  have hint : IntegrableOn (fun z : Plane => sin z.1) rectangle (volume.prod volume) :=
    (Real.continuous_sin.comp continuous_fst).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [rectangle,setIntegral_prod _ hint]
  simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (show 0 ≤ 2*π by positivity),
    sub_zero,integral_const_mul]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le pi_pos.le,integral_sin,
    cos_zero,cos_pi]
  ring

theorem no_global_potential :
    deRham open_punctured monopole_closed ≠ zeroClass open_punctured ∧
      ¬ ∃ A, Potential punctured monopole A := by
  apply flux_obstruction _ _ sphere sphere_inside
  rw [magnetic_flux]
  positivity


end
end Theory.MaxwellPotential
