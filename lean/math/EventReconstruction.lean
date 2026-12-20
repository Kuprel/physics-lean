import math.EventPlane
import math.EventClocks

/-!
# Joint reconstruction from a pair table and untimed experiments

The test uses no coordinates or timestamps on the event type. A successful
tuple identifies the first null coordinate with the integrated clock.
Different successful tuples determine the same force and predictions,
and the same metric on the intrinsic directions at every event.
-/

namespace Theory.EventGeometry.Plane
noncomputable section
open Wave JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator ContDiff

variable {E I : Type*} {L : Atlas 2 E I} {P : Table E} {o : E} {M : Marks E 2}
  {F G : Tidal 2} {T U : E → ℝ}

/-- A forward model. Only this side of the theorem mentions
a pre-existing assignment of coordinates. -/
def Model (P : Table E) (L : Atlas 2 E I) (o : E) (F : Tidal 2) (T : E → ℝ) : Prop :=
  ContDiff ℝ ∞ F.K ∧ T o = 0 ∧ L.Realizes F T ∧
    ∃ e : E ≃ Point 2, (∀ x, T x = (e x).1) ∧ P = Wave.sample (height F.K) e

/-- A test on the two families of observed probabilities. -/
structure Check (P : Table E) (L : Atlas 2 E I) (o : E) (M : Marks E 2) : Prop where
  wave : M.Passes (contrast P)
  raw : P = Wave.sample (M.field (contrast P) wave.full) (M.locate (contrast P))
  quadratic : M.field (contrast P) wave.full = height (force (M.field (contrast P) wave.full))
  sync : ∀ x, L.integrate o x = M.u (contrast P) x
  loop : L.Closed o
  localTests : ∀ i, Test (L.axis i) (L.observe i)
  matchForce : ∀ i (e : L.region i), force (M.field (contrast P) wave.full)
    (L.integrate o e.val) = L.localForce i (L.clock i e)

namespace Model

theorem onto (a : Model P L o F T) : Function.Surjective T := by
  obtain ⟨_,_,_,e,eq,_⟩ := a
  intro t
  exact ⟨e.symm (t,0,0),by rw [eq,Equiv.apply_symm_apply]⟩

theorem test (a : Model P L o F T) (c : L.Connected o) : ∃ M, Check P L o M := by
  obtain ⟨sm,z,real,e,sync,rfl⟩ := a
  have b := Wave.sample_marks (profile sm) e
  have a := b.passes (profile sm)
  have field := b.field_eq
  have loc := recover (profile sm) (sample_interval _ e)
  have u := recover_u (profile sm) (sample_interval _ e)
  have eq := real.agrees.unique c z
  refine ⟨Marks.pull e,a,?_,?_,?_,real.agrees.closed o,(real.consistent c z).2.1,?_⟩
  · rw [field,funext loc]
  · rw [field,force_height]
  · intro x
    rw [← eq,sync,u]
  · intro i x
    rw [field,force_height,← eq,real.force_eq]

theorem unique (a : Model P L o F T) (b : Model P L o G U)
    (c : L.Connected o) (cover : L.Covers) : T = U ∧ F = G :=
  Atlas.full_unique c cover a.2.1 b.2.1 a.onto a.2.2.1 b.2.2.1

theorem predictions_eq (a : Model P L o F T) (b : Model P L o G U)
    (c : L.Connected o) (cover : L.Covers) :
    T = U ∧ (EinsteinGeometry.Wave.Plane.wave a.1).patch.g =
      (EinsteinGeometry.Wave.Plane.wave b.1).patch.g ∧ predictions F T = predictions G U :=
  EinsteinGeometry.Wave.Coupled.global_prediction c cover a.2.1 b.2.1 a.onto
    a.2.2.1 b.2.2.1 a.1 b.1

end Model

namespace Check
variable (a : Check P L o M)

def inferred : Tidal 2 := tidal a.wave.profile

theorem model (c : L.Connected o) : Model P L o a.inferred (L.integrate o) := by
  refine ⟨force_smooth a.wave.profile,Atlas.base a.loop,
    (Atlas.realizes_iff c).mpr ⟨a.loop,a.localTests,a.matchForce⟩,
    M.grid _ a.wave.full,a.sync,?_⟩
  change P = Wave.sample (height (force (M.field _ _))) (M.locate _)
  rw [← a.quadratic]
  exact a.raw

theorem fit : M.Fits (contrast P) (height a.inferred.K) := by
  change M.Fits _ (height (force (M.field _ _)))
  rw [← a.quadratic]
  exact a.wave.fits

include a in
theorem geometry (p : E) :
    Valid P ∧ Born P ∧ dimension (contrast P) p = 4 ∧
      Lorentzian (contrast P) p 2 ∧ Metric (contrast P) p := by
  have b : Exact P 2 := ⟨M,a.wave,a.raw⟩
  obtain ⟨h,k,_,m⟩ := b.result p
  exact ⟨h,k,m⟩

theorem metric (p : E) (v w : Point 2) :
    (a.wave.regular p).pair ((a.wave.chart p).tangentEquiv v)
      ((a.wave.chart p).tangentEquiv w) =
    RayTransport.pair (RayTransport.atPoint (EinsteinGeometry.Wave.Plane.wave
      (F := a.inferred) (force_smooth a.wave.profile)).patch.g
        (point (M.locate (contrast P) p))) (point v) (point w) :=
  metric_eq (F := a.inferred) (force_smooth a.wave.profile) a.fit p v w

theorem curvature (u : ℝ) :
    a.inferred.K u = EinsteinGeometry.Wave.tides (EinsteinGeometry.Wave.Plane.wave
      (F := a.inferred) (force_smooth a.wave.profile)) u :=
  curvature_eq (F := a.inferred) (force_smooth a.wave.profile) a.fit u

end Check

theorem reconstruction (c : L.Connected o) (cover : L.Covers) :
    (∃ M, Check P L o M) ↔ ∃! q : (E → ℝ) × Tidal 2, Model P L o q.2 q.1 := by
  constructor
  · rintro ⟨M,a⟩
    refine ⟨(L.integrate o,a.inferred),a.model c,?_⟩
    rintro ⟨T,F⟩ b
    obtain ⟨e,f⟩ := Model.unique b (a.model c) c cover
    exact Prod.ext e f
  · rintro ⟨_,a,_⟩
    exact a.test c

/-- A family of concrete examples. Surjectivity of the first
projection gives the coverage needed by the clock theorem. -/
theorem existence (F : Tidal 2) (sm : ContDiff ℝ ∞ F.K) (e : E ≃ Point 2) (r : Fin 2) :
    ∃ (P : Table E) (L : Atlas 2 E ℝ) (o : E) (M : Marks E 2),
      L.Covers ∧ L.Connected o ∧ Check P L o M ∧
      Model P L o F (fun x => (e x).1) ∧ M.locate (contrast P) = ⇑e := by
  let T := fun x => (e x).1
  let o := e.symm 0
  have all : Function.Surjective T := fun t =>
    ⟨e.symm (t,0,0),by simp [T]⟩
  have z : T o = 0 := by simp [T,o]
  obtain ⟨L,cover,c,b,_,eq⟩ := Atlas.complete_on F r all z
  let P := Wave.sample (height F.K) e
  have m : Model P L o F T := ⟨sm,z,b,e,fun _ => rfl,rfl⟩
  have a := Wave.sample_marks (profile sm) e
  have loc : (Marks.pull e).locate (contrast P) = ⇑e :=
    funext (recover (profile sm) (sample_interval _ e))
  refine ⟨P,L,o,Marks.pull e,cover,c,?_,m,loc⟩
  refine ⟨a.passes (profile sm),?_,?_,?_,b.agrees.closed o,(b.consistent c z).2.1,?_⟩
  · rw [a.field_eq,loc]
  · rw [a.field_eq,force_height]
  · intro x
    rw [eq]
    exact (recover_u (profile sm) (sample_interval _ e) x).symm
  · intro i x
    rw [a.field_eq,force_height,eq,b.force_eq]

end
end Theory.EventGeometry.Plane
