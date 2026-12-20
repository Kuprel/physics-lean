import math.CoupledPredictions
import math.ProbabilitySource

/-!
# A joint reconstruction theorem for four-dimensional plane waves

Each untimed event supplies ten Gaussian comparisons. The data determine
the affine parameter, all metric components over the observed parameter
interval and the transition probabilities for arbitrary quantum states
between any pair of observed events. A trace test characterizes exact
Einstein–Maxwell realizations. The source itself need not be unique.
-/

namespace Theory.EinsteinGeometry.Wave.Coupled
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type*} {r : Fin 2} {P : E → Report 2} {F : Tidal 2} {τ : E → ℝ}

abbrev Slices (E : Type*) := E → ℝ → ℝ → ℝ → RayTransport.Mat

def slices (g : RayTransport.Field) (u : E → ℝ) : Slices E :=
  fun e v x y => RayTransport.atPoint g ![u e,v,x,y]

def matrixAt (K : Screen 2) (x y : ℝ) :=
  metric ((-1/2 : ℝ) * (K 0 0 * x^2 + K 1 1 * y^2) - K 0 1 * x * y)

theorem slice_value (sm : ContDiff ℝ ∞ F.K) (e : E) (v x y : ℝ) :
    slices (Plane.wave sm).patch.g τ e v x y = matrixAt (F.K (τ e)) x y := by
  let p : RayTransport.Pt := ![τ e,v,x,y]
  have h (i j : Fin 2) : point p ((Plane.entry sm i j).field 0) = F.K (τ e) i j := rfl
  have c (i : Fin 4) : point p (AntiDeSitter.coord i) = p i := rfl
  have val : point p (Plane.wave sm).H =
      (-1/2 : ℝ) * (F.K (τ e) 0 0 * x^2 + F.K (τ e) 1 1 * y^2) - F.K (τ e) 0 1 * x * y := by
    simp only [Plane.wave,Plane.height,map_sub,map_smul,map_add,map_mul,map_pow,h,c]
    simp [p]
  change (metric (Plane.wave sm).H).map (point p) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric,matrixAt,val]

def inferred (r : Fin 2) (P : E → Report 2) : Slices E :=
  fun e _ x y => matrixAt (force r P (time r P e)) x y

theorem geometry_eq (d : Describes r P F τ) (sm : ContDiff ℝ ∞ F.K) :
    slices (Plane.wave sm).patch.g τ = inferred r P := by
  funext e v x y
  rw [slice_value,inferred,d.elapsed,d.recovery (mem_range_self e)]

/-- The inferred matrix is a contraction of the curvature of this metric. -/
theorem on_axis (d : Describes r P F τ) (sm : ContDiff ℝ ∞ F.K) (e : E) :
    Raychaudhuri.screenTidal (RayTransport.rm (Plane.wave sm).patch.g
        (Plane.wave sm).patch.connection (axis (time r P e))) tangent crossAxis =
      force r P (time r P e) := by
  rw [Plane.on_axis,d.elapsed,d.recovery (mem_range_self e)]

structure Outcome (E : Type*) where
  parameter : E → ℝ
  geometry : Slices E
  transitions : E → E → Packet 2 → Packet 2 → ℝ

def outcome (g : RayTransport.Field) (F : Tidal 2) (u : E → ℝ) : Outcome E :=
  ⟨u,slices g u,predictions F u⟩

def Fits (r : Fin 2) (P : E → Report 2) (z : Outcome E) :=
  ∃ (F : Tidal 2) (sm : ContDiff ℝ ∞ F.K) (τ : E → ℝ),
    Describes r P F τ ∧ z = outcome (Plane.wave sm).patch.g F τ

/-- A smooth symmetric extension is required only because the wave
chart in the library is defined on all of real coordinate space. -/
def SmoothTest (r : Fin 2) (P : E → Report 2) :=
  Test r P ∧ ∃ k : ℝ → Screen 2, ContDiff ℝ ∞ k ∧
    (∀ t, (k t).IsSymm) ∧ EqOn k (force r P) (range (time r P))

theorem Fits.unique {z w : Outcome E} (f : Fits r P z) (g : Fits r P w) : z = w := by
  obtain ⟨F,sm,τ,d,rfl⟩ := f
  obtain ⟨G,sn,σ,h,rfl⟩ := g
  have e : τ = σ := d.elapsed.symm.trans h.elapsed
  rw [outcome,outcome,geometry_eq d,geometry_eq h,predictions_unique d h,e]

theorem metric_iff : SmoothTest r P ↔ ∃! z, Fits r P z := by
  constructor
  · rintro ⟨test,k,sm,sym,fit⟩
    let F : Tidal 2 := ⟨k,sm.continuous,sym⟩
    have h : Fits r P (outcome (Plane.wave (F := F) sm).patch.g F (time r P)) :=
      ⟨F,sm,time r P,test.realize fit,rfl⟩
    exact ⟨_,h,fun _ g => g.unique h⟩
  · rintro ⟨_,⟨F,sm,τ,h,_⟩,_⟩
    exact ⟨h.test,F.K,sm,F.symm,h.fit⟩

def SourceTest (κ : ℝ) (r : Fin 2) (P : E → Report 2) :=
  Test r P ∧ ∃ k : ℝ → Screen 2, ContDiff ℝ ∞ k ∧
    (∀ t, (k t).IsSymm) ∧ EqOn k (force r P) (range (time r P)) ∧
    ∃ a b : Profile, ∀ t, (k t).trace = κ * power a b t

def SourceFits (κ : ℝ) (r : Fin 2) (P : E → Report 2) (z : Outcome E) :=
  ∃ (X : Profiles) (τ : E → ℝ), X.κ = κ ∧ Describes r P X.field τ ∧
    z = outcome X.wave.patch.g X.field τ

variable {κ : ℝ} {z : Outcome E}

theorem SourceFits.fits (h : SourceFits κ r P z) : Fits r P z := by
  obtain ⟨X,τ,_,d,rfl⟩ := h
  exact ⟨X.field,X.smooth_field,τ,d,by rw [X.plane_metric]⟩

theorem source_iff : SourceTest κ r P ↔ ∃! z, SourceFits κ r P z := by
  constructor
  · rintro ⟨test,k,sm,sym,fit,a,b,tr⟩
    let F : Tidal 2 := ⟨k,sm.continuous,sym⟩
    obtain ⟨X,c,eq⟩ := Profiles.as_field (κ := κ) (F := F) sm a b tr
    have d : Describes r P X.field (time r P) := by rw [eq]; exact test.realize fit
    have h : SourceFits κ r P (outcome X.wave.patch.g X.field (time r P)) :=
      ⟨X,_,c,d,rfl⟩
    exact ⟨_,h,fun _ g => g.fits.unique h.fits⟩
  · rintro ⟨_,⟨X,τ,rfl,d,_⟩,_⟩
    exact ⟨d.test,X.field.K,X.smooth_field,X.field.symm,d.fit,
      X.a,X.b,fun t => tidal_trace X.a X.b X.p X.q X.κ t⟩

/-- At measured events the trace is fixed, even when the source is not. -/
theorem measured_power (X : Profiles) (d : Describes r P X.field τ) (e : E) :
    (force r P (time r P e)).trace = X.κ * power X.a X.b (time r P e) := by
  rw [d.elapsed,d.recovery (mem_range_self e)]
  exact tidal_trace X.a X.b X.p X.q X.κ _

end
end Theory.EinsteinGeometry.Wave.Coupled
