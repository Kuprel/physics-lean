import math.ProbabilityClockTest
import math.ProbabilityPlane

/-!
# Inferring a common affine parameter and a four-dimensional metric

Take one scalar quantum probe in each of two fixed transverse directions.
In the plane-wave chart with no mixed transverse term, the only joint
condition on two individually smooth records is equality of the times
they infer. The metric is determined over the observed parameter range.
-/

namespace Theory.EinsteinGeometry.Wave.Untimed
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Relational
open scoped Matrix.Norms.Operator ContDiff

/-- The scalar motion of one transverse mode. -/
def mode (a : Profile) : Tidal 1 :=
  ⟨fun t => Matrix.of fun _ _ => a.fn t,
    continuous_matrix (fun _ _ => a.smooth.continuous),fun _ => rfl⟩

def pair (a b : Profile) : Tidal 2 where
  K := fun t => !![a.fn t,0; 0,b.fn t]
  cont := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact continuous_const | exact a.smooth.continuous | exact b.smooth.continuous
  symm := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem smooth (a b : Profile) : ContDiff ℝ ∞ (pair a b).K := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Screen 2 :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h : ContDiff ℝ ∞ (fun t i j => (pair a b).K t i j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [pair] <;>
      first | exact contDiff_const | exact a.smooth | exact b.smooth
  exact L.contDiff.comp h

def geometry (a b : Profile) := Plane.wave (smooth a b)

/-- The two scalar coefficients are the actual normal curvatures along
the central null geodesic of the constructed Lorentzian metric. -/
theorem on_axis (a b : Profile) (t : ℝ) :
    Raychaudhuri.screenTidal (RayTransport.rm (geometry a b).patch.g
        (geometry a b).patch.connection (axis t)) tangent crossAxis =
      !![(mode a).K t 0 0,0; 0,(mode b).K t 0 0] :=
  Plane.on_axis (smooth a b) t

variable {E : Type*}

/-- Values of the metric for every choice of the other three coordinates. -/
abbrev Slices (E : Type*) := E → ℝ → ℝ → ℝ → RayTransport.Mat

def slices (a b : Profile) (τ : E → ℝ) : Slices E := fun e v x y =>
  RayTransport.atPoint (geometry a b).patch.g ![τ e,v,x,y]

theorem slice_value (a b : Profile) (τ : E → ℝ) (e : E) (v x y : ℝ) :
    slices a b τ e v x y =
      metric ((-1/2 : ℝ) * (a.fn (τ e) * x^2 + b.fn (τ e) * y^2)) := by
  let p : RayTransport.Pt := ![τ e,v,x,y]
  have h (i j : Fin 2) : point p ((Plane.entry (smooth a b) i j).field 0) =
      (pair a b).K (τ e) i j := rfl
  have c (i : Fin 4) : point p (AntiDeSitter.coord i) = p i := rfl
  have val : point p (geometry a b).H =
      (-1/2 : ℝ) * (a.fn (τ e) * x^2 + b.fn (τ e) * y^2) := by
    simp only [geometry,Plane.wave,Plane.height,map_sub,map_smul,map_add,map_mul,map_pow,h,c]
    simp [pair,p]
  change (metric (geometry a b).H).map (point p) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric,val]

/-- Smooth extendibility can be tested on the inferred scalar data. -/
def SmoothReading (P : E → Relational.Record) :=
  Compatible P ∧ ∃ a : Profile, ∀ e, a.fn (time P e) = tidal P e

def Consistent (P Q : E → Relational.Record) :=
  SmoothReading P ∧ SmoothReading Q ∧ time P = time Q

def Fits (P Q : E → Relational.Record) (r : (E → ℝ) × Slices E) :=
  ∃ a b : Profile, Describes P (mode a) r.1 ∧ Describes Q (mode b) r.1 ∧
    r.2 = slices a b r.1

def decode (P Q : E → Relational.Record) : (E → ℝ) × Slices E :=
  (time P,fun e _ x y => metric ((-1/2 : ℝ) * (tidal P e * x^2 + tidal Q e * y^2)))

variable {P Q : E → Relational.Record} {r : (E → ℝ) × Slices E}

theorem smooth_iff : SmoothReading P ↔ ∃ a : Profile, Describes P (mode a) (time P) := by
  constructor
  · rintro ⟨h,a,ha⟩
    obtain ⟨G,g⟩ := h.realized
    refine ⟨a,h.with_law ?_⟩
    rintro _ ⟨e,rfl⟩
    dsimp only
    rw [← duration_eq]
    change a.fn (time P e) = _
    rw [ha,g.recovery,g.coordinate,g.read_coefficient (Set.mem_range_self e)]
  · rintro ⟨a,h⟩
    exact ⟨h.compatible,a,fun e => (h.recovery e).symm⟩

theorem Fits.unique (h : Fits P Q r) : r = decode P Q := by
  obtain ⟨a,b,d,f,s⟩ := h
  apply Prod.ext
  · exact d.elapsed.symm
  · rw [s]
    funext e v x y
    simp only [slice_value,decode,d.recovery,f.recovery]
    rfl

/-- The clock and metric on the observed region are simultaneously unique.
No scalar is assumed to be a free or externally synchronized clock. -/
theorem metric_iff (P Q : E → Relational.Record) :
    Consistent P Q ↔ ∃! r, Fits P Q r := by
  constructor
  · rintro ⟨p,q,e⟩
    obtain ⟨a,d⟩ := smooth_iff.mp p
    obtain ⟨b,f⟩ := smooth_iff.mp q
    rw [← e] at f
    have h : Fits P Q (time P,slices a b (time P)) := ⟨a,b,d,f,rfl⟩
    exact ⟨_,h,fun _ g => g.unique.trans h.unique.symm⟩
  · rintro ⟨r,⟨a,b,d,f,_⟩,_⟩
    refine ⟨smooth_iff.mpr ⟨a,?_⟩,smooth_iff.mpr ⟨b,?_⟩,d.elapsed.trans f.elapsed.symm⟩
    · rw [d.elapsed]; exact d
    · rw [f.elapsed]; exact f

open Set Filter Topology in
/-- Every pair of smooth profiles supplies records passing the test on
some common interval around the launch. -/
theorem common_branch (a b : Profile) :
    ∃ I : Set ℝ, 0 ∈ I ∧ IsOpen I ∧
      Consistent (fun e : I => sample (mode a) 0 e.val)
        (fun e : I => sample (mode b) 0 e.val) := by
  have reg (d : Profile) : ∀ᶠ t in 𝓝 (0:ℝ), A (mode d) 0 t ≠ 0 :=
    (rate_A (mode d) 0).continuousAt.eventually_ne (by simp [A,JacobiEvolution.J,initial (mode d).cont])
  obtain ⟨u,v,z,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((reg a).and (reg b))
  let I := Ioo u v
  let τ := fun e : I => e.val
  have rng : range τ = I := by ext; simp [τ]
  have ok (d : Profile) (nz : ∀ t ∈ I, A (mode d) 0 t ≠ 0) :
      Describes (fun e : I => sample (mode d) 0 e.val) (mode d) τ := by
    constructor
    · rw [rng]; exact isOpen_Ioo
    · rw [rng]; exact convex_Ioo u v
    · rw [rng]; exact z
    · rw [rng]; exact nz
    · intro; rfl
  have left := ok a (fun _ m => (sub m).1)
  have right := ok b (fun _ m => (sub m).2)
  refine ⟨I,z,isOpen_Ioo,(metric_iff _ _).mpr ?_⟩
  have fit : Fits (fun e : I => sample (mode a) 0 e.val)
      (fun e : I => sample (mode b) 0 e.val) (τ,slices a b τ) :=
    ⟨a,b,left,right,rfl⟩
  exact ⟨_,fit,fun _ h => h.unique.trans fit.unique.symm⟩

end
end Theory.EinsteinGeometry.Wave.Untimed
