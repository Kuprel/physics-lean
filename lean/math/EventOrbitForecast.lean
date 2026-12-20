import math.EventOneClock
import math.CoupledPredictions

/-!
# A consistency test and predictions away from the calibration event

From one usable record recover the clock reading, generator and
initial force. Integrating the linear rotation equation determines
the force at every other time. Reproducing all 42 entries, including
the reference readings, is part of the test.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

def evolution (W : Mat) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun K => K*W - W*K
    map_add' := by intros; rw [add_mul,mul_add]; abel
    map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl }

theorem rotation_unique {F G : Tidal 3} {W : Mat} (f : Full.Rotating F W)
    (g : Full.Rotating G W) (e : F.K 0 = G.K 0) : F = G := by
  have k := Dyson.trajectory_unique (L := fun _ => evolution W)
    continuous_const (x := F.K) (y := G.K) f g e
  cases F
  cases G
  congr

private def flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (s : ℝ) (x : E) := Dyson.U (fun _ => L) 0 s x

def forecast (p : Snapshot) (s : ℝ) :=
  flow (evolution (Full.spin p)) s (Full.initialForce p)

def Predicts (p : Snapshot) (F : Tidal 3) :=
  F.K = forecast p

def Check (p : Snapshot) : Prop :=
  Full.Good p ∧
    ∃ (C : Circle) (Q : Mat), C.m = mass (Full.initialForce p) ∧
      C.r = distance (Full.initialForce p) ∧ Q * Qᵀ = 1 ∧
      C.rotation Q = Full.spin p ∧
      (C.experiment Q).K 0 = Full.initialForce p ∧
      p = Full.sample (C.experiment Q) (Full.clock p)

theorem check_iff (p : Snapshot) :
    Check p ↔ Full.Good p ∧ ∃ C t, Observed p C t := by
  constructor
  · rintro ⟨g,C,Q,_,_,o,_,_,e⟩
    exact ⟨g,C,_,Q,o,e⟩
  · rintro ⟨g,C,t,Q,o,e⟩
    have d : Observed p C t := ⟨Q,o,e⟩
    obtain ⟨c,k⟩ := d.recover g
    subst p
    obtain ⟨w,a⟩ := Full.recover (C.rotating Q o) (C.rotation_skew Q) g
    exact ⟨g,C,Q,k.mass_eq.symm,k.distance_eq.symm,o,w.symm,a.symm,by rw [c]⟩

variable {p : Snapshot} {C : Circle} {Q : Mat} {t : ℝ}

theorem forecast_exact (g : Full.Good p) (o : Q*Qᵀ = 1)
    (e : p = Full.sample (C.experiment Q) t) : Predicts p (C.experiment Q) := by
  subst p
  have h := C.rotating Q o
  obtain ⟨w,k⟩ := Full.recover h (C.rotation_skew Q) g
  funext s
  rw [forecast,w,k]
  exact Dyson.solution (L := fun _ => evolution (C.rotation Q)) continuous_const
    (x := (C.experiment Q).K) h 0 s

theorem forecast_unique (a : Check p) : ∃! F : Tidal 3, Predicts p F := by
  obtain ⟨g,C,t,Q,o,e⟩ := (check_iff p).mp a
  have d := forecast_exact g o e
  refine ⟨_,d,fun G k => ?_⟩
  have r : G.K = (C.experiment Q).K := k.trans d.symm
  generalize C.experiment Q = F at *
  cases G
  cases F
  congr

def future {p : Snapshot} (h : Check p) :=
  (forecast_unique h).exists.choose

theorem all_transitions (h : Check p) (o : Q*Qᵀ = 1)
    (e : p = Full.sample (C.experiment Q) t) :
    (∀ s, Full.sample (future h) s = Full.sample (C.experiment Q) s) ∧
    predictions (future h) id = predictions (C.experiment Q) id := by
  have a : future h = C.experiment Q :=
    (forecast_unique h).unique (forecast_unique h).exists.choose_spec (forecast_exact h.1 o e)
  simp [a]

end
end Theory.EventGeometry.Orbital
