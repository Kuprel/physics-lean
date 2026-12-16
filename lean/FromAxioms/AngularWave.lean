import FromAxioms.LightConeFrame

/-!
# The angular part of the three-dimensional wave operator

Integrate the two angular derivatives over a polar rectangle. The
coefficient sin θ is kept inside the derivatives so that the formulas
hold even at the poles.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff

def dir (u : Event) (f : Scalar) (x : Event) := fderiv ℝ f x u
def wave (f : Scalar) : Scalar :=
  dir T (dir T f) - dir X (dir X f) - dir Y (dir Y f) - dir Z (dir Z f)

variable {f : Scalar}

theorem smooth_dir (u : Event) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dir u f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_wave (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wave f) :=
  (((smooth_dir T (smooth_dir T hf)).sub (smooth_dir X (smooth_dir X hf))).sub
    (smooth_dir Y (smooth_dir Y hf))).sub (smooth_dir Z (smooth_dir Z hf))

theorem dir_dir (hf : ContDiff ℝ ∞ f) (x u v : Event) :
    dir u (dir v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have h := ((hf.fderiv_right (show ∞ + 1 ≤ (∞:ℕ∞ω) by simp)).differentiable
    (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  unfold dir
  rw [h.fderiv]
  simp

theorem commute (hf : ContDiff ℝ ∞ f) (u v : Event) :
    dir u (dir v f) = dir v (dir u f) := by
  funext x
  rw [dir_dir hf,dir_dir hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq _ _

theorem cone_smooth (x : Event) (r : ℝ) : ContDiff ℝ ∞ (onCone x r) :=
  by unfold onCone; have h := smooth_shift; fun_prop

def dTheta (f : Scalar) (x : Event) (r : ℝ) (p : Plane) :=
  let D := fderiv ℝ f (onCone x r p)
  let H := fderiv ℝ (fderiv ℝ f) (onCone x r p)
  cos p.1 * D (a p) + sin p.1 * (H (r • a p) (a p) + D (-shift p))

def dPhi (f : Scalar) (x : Event) (r : ℝ) (p : Plane) :=
  let D := fderiv ℝ f (onCone x r p)
  let H := fderiv ℝ (fderiv ℝ f) (onCone x r p)
  Neg.neg (H (r • sin p.1 • b p) (b p) + D (-equator p))

set_option maxHeartbeats 550000 in
theorem angle_zero (hf : ContDiff ℝ ∞ f) (x : Event) (r : ℝ) :
    (∫ p in rectangle, dTheta f x r p - dPhi f x r p ∂(volume.prod volume)) = 0 := by
  let D := fderiv ℝ f
  let Q := fun p : Plane => sin p.1 * D (onCone x r p) (a p)
  let P := fun p => -D (onCone x r p) (b p)
  have hd : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  have hD := hd.continuous.comp (cone_smooth x r).continuous
  have hH := (hd.continuous_fderiv (by simp)).comp (cone_smooth x r).continuous
  have he : Continuous equator := by
    rw [show equator = _ from funext eq_xy]
    fun_prop
  refine closed_rectangle (P := P) (Q := Q) ?_ ?_ ?_ ?_ ?_ ?_
  · have h := smooth_a.continuous
    exact ((Real.continuous_cos.comp continuous_fst).mul (hD.clm_apply h) |>.add
      ((Real.continuous_sin.comp continuous_fst).mul
        (((hH.clm_apply ((continuous_const (y := r)).smul h)).clm_apply h).add
          (hD.clm_apply smooth_shift.continuous.neg)))).continuousOn
  · have h := smooth_b.continuous
    exact ((((hH.clm_apply ((continuous_const (y := r)).smul
      ((Real.continuous_sin.comp continuous_fst).smul h))).clm_apply h).add
        (hD.clm_apply he.neg)).neg).continuousOn
  · intro s t _
    exact (hasDerivAt_sin s).mul ((((hd.differentiable (by simp)
      (onCone x r (s,t))).hasFDerivAt.comp_hasDerivAt
        (f := fun z => onCone x r (z,t)) s (cone_s x r s t)).clm_apply (turn_theta s t)))
  · intro s t _
    exact ((((hd.differentiable (by simp) (onCone x r (s,t))).hasFDerivAt.comp_hasDerivAt
      (f := fun z => onCone x r (s,z)) t (cone_t x r s t)).clm_apply (turn_phi s t))).neg
  · intro t
    simp [Q]
  · intro s
    simp [P,onCone,shift,(sphere.seam s).1,b]


end
end FromAxioms.Retarded

/-!
# A radial primitive for the retarded wave integral
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff
variable {f : Event → ℝ}
set_option maxHeartbeats 500000

def edge (f : Scalar) (x : Event) (r : ℝ) (p : Plane) :=
  sin p.1 * (f (onCone x r p) + r * dir (shift p + T) f (onCone x r p))

def density (f : Scalar) (x : Event) (r : ℝ) (p : Plane) :=
  sin p.1 * (r * f (onCone x r p))

theorem radius_step (x : Event) (p : Plane) (r : ℝ) :
    HasDerivAt (fun t => onCone x t p) (shift p - T) r := by
  unfold onCone
  simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (shift p - T)).const_add x

theorem angular_terms (f : Scalar) (x : Event) (r : ℝ) (p : Plane) :
    let y := onCone x r p
    let D := fderiv ℝ f y
    let H := fderiv ℝ (fderiv ℝ f) y
    dTheta f x r p - dPhi f x r p =
      sin p.1 * (r * (H X X + H Y Y + H Z Z - H (shift p) (shift p)) - 2 * D (shift p)) := by
  dsimp only [dTheta,dPhi]
  rw [decompose p,← frame _ p]
  simp only [map_neg,map_add,map_smul,smul_apply,smul_eq_mul]
  ring

theorem edge_deriv (hf : ContDiff ℝ ∞ f) (x : Event) (r : ℝ) (p : Plane) :
    HasDerivAt (fun t => edge f x t p)
      (-(dTheta f x r p - dPhi f x r p) - density (wave f) x r p) r := by
  let y := onCone x r p
  let D := fderiv ℝ f y
  let H := fderiv ℝ (fderiv ℝ f) y
  have hg (g : Scalar) (h : ContDiff ℝ ∞ g) :
      HasDerivAt (fun t => g (onCone x t p)) (dir (shift p - T) g y) r :=
    ((h.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt
      (f := fun t => onCone x t p) r (radius_step x p r)
  have hh := ((hg f hf).add ((hasDerivAt_id' r).mul
    (hg _ (smooth_dir (shift p + T) hf)))).const_mul (sin p.1)
  have he : H (shift p) T = H T (shift p) := by
    simpa only [dir_dir hf] using congrFun (commute hf (shift p) T) y
  convert hh using 1 <;> try rfl
  rw [angular_terms]
  simp only [density,wave,Pi.sub_apply,dir_dir hf]
  change -(sin p.1 * (r * (H X X + H Y Y + H Z Z - H (shift p) (shift p)) -
    2 * D (shift p))) - sin p.1 * (r * (H T T - H X X - H Y Y - H Z Z)) =
    sin p.1 * (D (shift p - T) + (1 * D (shift p + T) + r * H (shift p - T) (shift p + T)))
  simp only [map_add,map_sub,sub_apply,he]
  ring


abbrev solid := (volume : Measure ℝ).prod (volume : Measure ℝ)
theorem compact_angles : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc

def boundary (f : Scalar) (x : Event) (r : ℝ) :=
  ∫ p in rectangle, edge f x r p ∂solid

def source (f : Scalar) (x : Event) (r : ℝ) :=
  ∫ p in rectangle, density f x r p ∂solid

theorem edge_smooth (hf : ContDiff ℝ ∞ f) (x : Event) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => edge f x z.1 z.2) := by
  have hn := smooth_shift
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold edge onCone dir
  fun_prop

theorem smooth_density (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Event × ℝ × Plane => density f z.1 z.2.1 z.2.2) := by
  have hn := smooth_shift
  unfold density onCone
  fun_prop

theorem source_smooth (hf : ContDiff ℝ ∞ f) (x : Event) :
    ContDiff ℝ ∞ (source f x) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Plane => density f x z.1 z.2) :=
    (smooth_density hf).comp (f := fun y : ℝ × Plane => (x,y))
      (contDiff_const.prodMk contDiff_id)
  rw [← contDiffOn_univ]
  exact smooth_integral (μ := solid) (H := fun z : ℝ × Plane => density f x z.1 z.2)
    isOpen_univ compact_angles (fun _ _ _ _ => h.contDiffAt)

theorem boundary_deriv (hf : ContDiff ℝ ∞ f) (x : Event) (r : ℝ) :
    HasDerivAt (boundary f x) (-source (wave f) x r) r := by
  let H := fun z : ℝ × Plane => edge f x z.1 z.2
  have hs : ContDiff ℝ ∞ H := edge_smooth hf x
  have hd := (under_integral (μ := solid) (H := H) isOpen_univ compact_angles
    (fun _ _ _ _ => hs.contDiffAt) (mem_univ r)).hasDerivAt
  have hi : IntegrableOn (fun p => dx H (r,p)) rectangle solid :=
    slice_int compact_angles (fun _ _ => dx_smooth hs.contDiffAt)
  have he (p : Plane) : dx H (r,p) 1 = -(dTheta f x r p - dPhi f x r p) -
      density (wave f) x r p :=
    (dx_spec (x := r) (t := p) (H := H) hs.contDiffAt).hasDerivAt.unique (edge_deriv hf x r p)
  have hj : IntegrableOn (fun p => dx H (r,p) 1) rectangle solid :=
    slice_int (H := fun z => dx H z 1) compact_angles
      (fun _ _ => (dx_smooth hs.contDiffAt).clm_apply contDiffAt_const)
  have hk : IntegrableOn (density (wave f) x r) rectangle solid :=
    ((smooth_density (smooth_wave hf)).continuous.comp (f := fun p => (x,r,p))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
      compact_angles
  have hl : IntegrableOn (fun p => -(dTheta f x r p - dPhi f x r p)) rectangle solid := by
    simpa only [Pi.add_def,he,sub_add_cancel] using hj.add hk
  rw [ContinuousLinearMap.integral_apply hi] at hd
  simp_rw [he] at hd
  rw [integral_sub hl hk,integral_neg,angle_zero hf,neg_zero,zero_sub] at hd
  exact hd


end
end FromAxioms.Retarded
