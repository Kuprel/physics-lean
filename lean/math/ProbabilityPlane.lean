import math.ProbabilityWidths
import math.WaveTomography

/-!
# Constructing a Lorentzian wave metric from transition probabilities

The input is a table p of three positive real functions. In the fixed
quadratic plane wave chart no coefficient of the metric is supplied.
The additional source test for Einstein–Maxwell waves uses only p as well.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature JacobiEvolution JacobiEvolution.Record
open AntiDeSitter (coord coord_deriv)
open scoped Matrix.Norms.Operator ContDiff

namespace Plane

variable {F : Tidal 2} (sm : ContDiff ℝ ∞ F.K)

/-- A coefficient of the quadratic profile. -/
def entry {F : Tidal 2} (sm : ContDiff ℝ ∞ F.K) (i j : Fin 2) : Profile :=
  let L : Screen 2 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  ⟨fun t => F.K t i j, L.contDiff.comp sm⟩

def height (a b c : Profile) : SmoothFn 4 :=
  (-1/2 : ℝ) • (a.field 0 * coord 2 ^ 2 + c.field 0 * coord 3 ^ 2) -
    b.field 0 * coord 2 * coord 3

def wave {F : Tidal 2} (sm : ContDiff ℝ ∞ F.K) : Wave (SmoothFn 4) where
  δ := smoothD 4
  commute := smoothD_commuting 4
  H := height (entry sm 0 0) (entry sm 0 1) (entry sm 1 1)
  parallel := by
    simp [height,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_smul,
      Profile.partial_field,coord_deriv]

private theorem hessian (a b c : Profile) (i j : Fin 2) :
    smoothD 4 i.succ.succ (smoothD 4 j.succ.succ (height a b c)) =
      -(!![a.field 0,b.field 0; b.field 0,c.field 0] : Matrix (Fin 2) (Fin 2) (SmoothFn 4)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [height,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_smul,
      Profile.partial_field,coord_deriv,two_mul,mul_add] <;> module

theorem curvature_eq (t : ℝ) : tides (wave sm) t = F.K t := by
  ext i j
  have side (k : Fin 2) : k.succ.succ = 2 ∨ k.succ.succ = 3 := by fin_cases k <;> decide
  change point (axis t) (curvature (wave sm).patch.δ (wave sm).patch.connection
    i.succ.succ 0 j.succ.succ 0) = _
  rw [(wave sm).transverse_curvature _ _ (side i) (side j)]
  simp only [wave,hessian,neg_neg]
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact (F.symm t).apply 1 0
  · rfl

theorem on_axis (t : ℝ) :
    Raychaudhuri.screenTidal (RayTransport.rm (wave sm).patch.g
      (wave sm).patch.connection (axis t)) tangent crossAxis = F.K t := by
  ext i k
  simp [Raychaudhuri.screenTidal,Raychaudhuri.tidalForm,crossAxis,tangent,
    Pi.single_apply,mul_ite,ite_mul]
  change RayTransport.ev (axis t) ((metric (wave sm).H * curvature (smoothD 4)
    (wave sm).patch.connection k.succ.succ 0) i.succ.succ 0) = _
  refine Eq.trans (b := tides (wave sm) t k i) ?_ ?_
  · fin_cases i <;> simp [metric,Matrix.mul_apply,Fin.sum_univ_four,point_ev,tides,wave]
  · rw [curvature_eq]
    exact (F.symm t).apply i k

theorem central (t : ℝ) :
    RayTransport.atPoint (wave sm).patch.g (axis t) = metric (0 : ℝ) ∧
    ∀ v, RayTransport.connection (wave sm).patch.connection (axis t) v = 0 := by
  have hh : point (axis t) (wave sm).H = 0 := by
    simp [wave,height,axis_second,axis_third]
  have hd (i : Fin 4) : point (axis t) ((wave sm).δ i (wave sm).H) = 0 := by
    simp [wave,height,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_smul,
      axis_second,axis_third]
  constructor
  · change (metric (wave sm).H).map (RayTransport.ev (axis t)) = _
    ext i k
    fin_cases i <;> fin_cases k <;> simp [metric,point_ev,hh]
  · intro v
    rw [(wave sm).connection,RayTransport.connection]
    apply Finset.sum_eq_zero
    intro i _
    suffices RayTransport.atPoint ((wave sm).symbols i) (axis t) = 0 by rw [this,smul_zero]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [RayTransport.atPoint,symbols,block,point_ev,apply_ite (point (axis t)),hd]

/-- Position, parallel transport and a normalized null screen for the recovered metric. -/
theorem null_ray (t : ℝ) :
    HasDerivAt axis tangent t ∧
    (∀ v : RayTransport.Pt, HasDerivAt (fun _ : ℝ => v)
      (-(RayTransport.connection (wave sm).patch.connection (axis t) tangent *ᵥ v)) t) ∧
    RayTransport.pair (RayTransport.atPoint (wave sm).patch.g (axis t)) tangent tangent = 0 ∧
    ∀ i k, RayTransport.pair (RayTransport.atPoint (wave sm).patch.g (axis t))
        tangent (crossAxis i) = 0 ∧
      RayTransport.pair (RayTransport.atPoint (wave sm).patch.g (axis t))
        (crossAxis i) (crossAxis k) = if i = k then 1 else 0 := by
  rw [(central sm t).1, (central sm t).2]
  refine ⟨axis_deriv t, ?_, ?_, ?_⟩
  · intro v
    rw [zero_mulVec,neg_zero]
    exact hasDerivAt_const t v
  · simp [RayTransport.pair,tangent,metric,mulVec,dotProduct,Pi.single_apply]
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [RayTransport.pair,tangent,crossAxis,metric,mulVec,dotProduct,Pi.single_apply]

theorem lorentzian (x : Fin 4 → ℝ) :
    ∃ E : Null.Form 3, Null.Frame ((point x).mapMatrix (wave sm).patch.g) E :=
  ⟨_, (wave sm).signature (point x)⟩

variable {p : Table} {s : ℝ}

/-- Membership in the quadratic chart, with the record of its actual
central tidal operator. The operator identity is proved in `on_axis`. -/
def Fits (p : Table) (s : ℝ) (g : RayTransport.Field) :=
  ∃ (F : Tidal 2) (h : ContDiff ℝ ∞ F.K), (wave h).patch.g = g ∧ record F s = p

theorem metric_iff :
    Consistent p s ↔ ∃! g : RayTransport.Field, Fits p s g := by
  constructor
  · intro h
    obtain ⟨F,⟨sm,e⟩,unique⟩ := consistent_iff.mp h
    refine ⟨(wave sm).patch.g, ⟨F,sm,rfl,e⟩, ?_⟩
    rintro _ ⟨B,hb,rfl,eb⟩
    obtain rfl := unique B ⟨hb,eb⟩
    rfl
  · rintro ⟨_,⟨F,sm,_,rfl⟩,_⟩
    exact necessary sm s

end Plane
end
end Theory.EinsteinGeometry.Wave
