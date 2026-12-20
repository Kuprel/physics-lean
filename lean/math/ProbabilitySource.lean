import math.ProbabilityPlane

/-!
# Recognizing exact Einstein–Maxwell waves in the probability data

Test the trace of the inferred operator for a smooth sum of two squares.
This includes vacuum profiles and radiation profiles with zeros.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature JacobiEvolution JacobiEvolution.Record
open scoped Matrix.Norms.Operator ContDiff

namespace Profiles

theorem smooth_field (X : Profiles) : ContDiff ℝ ∞ X.field.K := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Screen 2 :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h : ContDiff ℝ ∞ (fun t i j => X.field.K t i j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have ca := X.a.smooth
    have cb := X.b.smooth
    have cp := X.p.smooth
    have cq := X.q.smooth
    simp_rw [field,wave,tidal_formula]
    fin_cases i <;> fin_cases j <;> simp [power] <;> fun_prop
  exact L.contDiff.comp h

theorem plane_metric (X : Profiles) :
    (Plane.wave X.smooth_field).patch.g = X.wave.patch.g := by
  suffices (Plane.wave X.smooth_field).H = X.wave.H from congrArg metric this
  apply point_separates
  intro x
  have e (i j : Fin 2) :
      point x ((Plane.entry X.smooth_field i j).field 0) = X.field.K (x 0) i j := rfl
  change point x (Plane.height _ _ _) =
    X.p.fn (x 0) * (x 2 ^ 2 - x 3 ^ 2) + X.q.fn (x 0) * (2 * x 2 * x 3) -
    X.κ / 4 * (power X.a X.b (x 0) * (x 2 ^ 2 + x 3 ^ 2))
  have c (i : Fin 4) : point x (AntiDeSitter.coord i) = x i := rfl
  simp [Plane.height,e,c]
  simp [field,wave,tidal_formula]
  ring

/-- The trace of the inferred operator must be the intensity of a smooth
pair of real profiles, multiplied by the specified coupling. -/
def SourceTest (κ : ℝ) (p : Table) :=
  ∃ a b : Profile, ∀ t, (Width.force (decode p) t).trace = κ * power a b t

variable {κ s : ℝ} {p : Table}

theorem as_field {F : Tidal 2} (sm : ContDiff ℝ ∞ F.K)
    (a b : Profile) (tr : ∀ t, (F.K t).trace = κ * power a b t) :
    ∃ X : Profiles, X.κ = κ ∧ X.field = F := by
  let r : Profile := ⟨fun t => (F.K t 1 1 - F.K t 0 0) / 4,
    ((Plane.entry sm 1 1).smooth.sub (Plane.entry sm 0 0).smooth).div_const 4⟩
  let z : Profile := ⟨fun t => -(F.K t 0 1) / 2,
    (Plane.entry sm 0 1).smooth.neg.div_const 2⟩
  refine ⟨⟨a,b,r,z,κ⟩,rfl,?_⟩
  suffices ∀ A B : Tidal 2, A.K = B.K → A = B by
    apply this
    funext t
    change tides (coupled a b r z κ) t = F.K t
    rw [tidal_formula,← tr t]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r,z,trace,Fin.sum_univ_two] <;>
      linarith [(F.symm t).apply 0 1]
  intro A B e
  cases A; cases B; congr

def Fits (κ : ℝ) (p : Table) (s : ℝ) (g : RayTransport.Field) :=
  ∃ X : Profiles, X.κ = κ ∧ X.wave.patch.g = g ∧ record X.field s = p

theorem source_iff :
    Consistent p s ∧ SourceTest κ p ↔ ∃! g : RayTransport.Field, Fits κ p s g := by
  constructor
  · rintro ⟨h,a,b,tr⟩
    obtain ⟨X,k,e⟩ := as_field (F := h.2.field) h.2.force_smooth a b tr
    have r : record X.field s = p := by rw [e]; exact h.produces
    refine ⟨X.wave.patch.g, ⟨X,k,rfl,r⟩, ?_⟩
    rintro _ ⟨Y,_,rfl,hy⟩
    apply (Y.metric_iff X).mpr
    exact (consistent_iff.mp h).unique ⟨Y.smooth_field,hy⟩ ⟨X.smooth_field,r⟩
  · rintro ⟨_,⟨X,rfl,rfl,rfl⟩,_⟩
    have h := necessary X.smooth_field s
    refine ⟨h,X.a,X.b,fun t => ?_⟩
    rw [← h.2.unique (F := X.field) (decode_record X.field s).symm]
    exact tidal_trace X.a X.b X.p X.q X.κ t

theorem positive_source (hk : 0 < κ) (h : Consistent p s)
    (pos : ∀ t, 0 < (Width.force (decode p) t).trace) :
    ∃! g : RayTransport.Field, Fits κ p s g := by
  obtain ⟨X,k,e⟩ := realize (F := h.2.field) h.2.force_smooth pos hk
  apply source_iff.mp
  refine ⟨h,X.a,X.b,fun t => ?_⟩
  change (h.2.field.K t).trace = _
  rw [← e,← k]
  exact tidal_trace X.a X.b X.p X.q X.κ t

end Profiles
end
end Theory.EinsteinGeometry.Wave
