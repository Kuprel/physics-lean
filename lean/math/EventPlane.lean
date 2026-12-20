import math.EventQuantumWave
import math.CoupledPlane

/-!
# The metric field and the tidal matrix of a recovered plane wave

Three transverse evaluations give the two diagonal entries and the
mixed entry of the force at any recovered null parameter. This identifies
the polarized form with the existing four-dimensional metric and the
force with its calculated tidal curvature.
-/

namespace Theory.EventGeometry.Plane
noncomputable section
open Wave Matrix JacobiEvolution
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type*} {D : Table E} {M : Marks E 2} {F : Tidal 2} {h : Point 2 → ℝ}

def height (K : ℝ → Screen 2) (z : Point 2) : ℝ :=
  -(K z.1 0 0 * z.2.2 0 ^ 2 + K z.1 1 1 * z.2.2 1 ^ 2) -
    2 * K z.1 0 1 * z.2.2 0 * z.2.2 1

theorem profile (sm : ContDiff ℝ ∞ F.K) : Profile (height F.K) := by
  constructor
  · have c (i j : Fin 2) : ContDiff ℝ ∞ (fun z : Point 2 => F.K z.1 i j) :=
      (EinsteinGeometry.Wave.Plane.entry sm i j).smooth.comp contDiff_fst
    exact (((c 0 0).mul (by fun_prop : ContDiff ℝ ∞ (fun z : Point 2 => z.2.2 0 ^ 2))).add
      ((c 1 1).mul (by fun_prop : ContDiff ℝ ∞ (fun z : Point 2 => z.2.2 1 ^ 2)))).neg.sub
      (((contDiff_const.mul (c 0 1)).mul (by fun_prop)).mul (by fun_prop))
  · intros; simp [height]

def force (h : Point 2 → ℝ) (u : ℝ) : Screen 2 :=
  let a := h (u,0,![1,0])
  let b := h (u,0,![0,1])
  let c := (a + b - h (u,0,![1,1]))/2
  !![-a,c;c,-b]

theorem force_symm (h : Point 2 → ℝ) (u : ℝ) : (force h u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem force_smooth (hh : Profile h) : ContDiff ℝ ∞ (force h) := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Screen 2 :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have c : ContDiff ℝ ∞ (fun t i j => force h t i j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have s := hh.smooth
    fin_cases i <;> fin_cases j <;> simp [force] <;> fun_prop
  exact L.contDiff.comp c

def tidal (hh : Profile h) : Tidal 2 := ⟨force h,(force_smooth hh).continuous,force_symm h⟩

theorem force_height (F : Tidal 2) : force (height F.K) = F.K := by
  ext t i j
  have a : F.K t 0 1 = F.K t 1 0 := (F.symm t).apply 1 0
  fin_cases i <;> fin_cases j <;> simp [force,height,a] <;> ring

def point (z : Point 2) : RayTransport.Pt := ![z.1,z.2.1,z.2.2 0,z.2.2 1]

theorem point_add (x y : Point 2) : point (x+y) = point x + point y := by
  ext i
  fin_cases i <;> rfl

theorem pair_value (sm : ContDiff ℝ ∞ F.K) (z v w : Point 2) :
    RayTransport.pair (RayTransport.atPoint (EinsteinGeometry.Wave.Plane.wave sm).patch.g
      (point z)) (point v) (point w) =
    (form (height F.K z) (v+w) - form (height F.K z) v - form (height F.K z) w)/2 := by
  have a : RayTransport.atPoint (EinsteinGeometry.Wave.Plane.wave sm).patch.g (point z) =
      EinsteinGeometry.Wave.Coupled.matrixAt (F.K z.1) (z.2.2 0) (z.2.2 1) :=
    EinsteinGeometry.Wave.Coupled.slice_value (τ := id) sm z.1 _ _ _
  rw [a]
  simp [EinsteinGeometry.Wave.Coupled.matrixAt,EinsteinGeometry.Wave.metric,point,
    RayTransport.pair,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,form,height]
  ring

theorem metric_eq (sm : ContDiff ℝ ∞ F.K) (b : M.Fits D (height F.K))
    (p : E) (v w : Point 2) :
    let a := b.passes (profile sm)
    (a.regular p).pair ((a.chart p).tangentEquiv v) ((a.chart p).tangentEquiv w) =
    RayTransport.pair (RayTransport.atPoint (EinsteinGeometry.Wave.Plane.wave sm).patch.g
      (point (M.locate D p))) (point v) (point w) := by
  dsimp only
  rw [Regular.pair,← map_add,Marks.Passes.recovered_square,Marks.Passes.recovered_square,
    Marks.Passes.recovered_square,b.2.1,pair_value]

theorem curvature_eq (sm : ContDiff ℝ ∞ F.K) (b : M.Fits D (height F.K)) (u : ℝ) :
    force (M.field D b.1) u =
      EinsteinGeometry.Wave.tides (EinsteinGeometry.Wave.Plane.wave sm) u := by
  rw [b.field_eq,force_height,EinsteinGeometry.Wave.Plane.curvature_eq]

end
end Theory.EventGeometry.Plane
