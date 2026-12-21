import checks.CheckSparseRecovery
import checks.CheckSparseTrain
import math.PhaseAlignment

/-!
# Recovering the character space from sparse unselected averages

Each mixed moment comes from a long train of possibly reflected
words. The incoming data consist solely of ordinary unselected
correlations. The conclusion does not prescribe a distinguished
point in either character space.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

open Hierarchy Reconstruction
variable {g : GaugeGroup} {C : WilsonFamily g} {δ : ℕ → ℝ} {S : Set Space} {n : ℕ}
  {T U : Hierarchy C} {M : Maxwell.Reference g} {D : WilsonData M C}

def Agree (δ : ℕ → ℝ) (S : Set Space) (T U : Hierarchy C) : Prop :=
  ∀ w : Probe C δ S, read T none w.val.val = read U none w.val.val

theorem same_moments (t : Law D T) (u : Law D U) (h : Agree δ S T U) :
    PhaseMoments.Same T.phaseMeasure U.phaseMeasure (reading δ S T) (reading δ S U) := by
  intro k p b
  have a := t.trains k (fun j => (p j).val) b
  have c := u.trains k (fun j => (p j).val) b
  refine tendsto_nhds_unique (a.congr' ?_) c
  filter_upwards [trains D p b] with n hn
  exact h ⟨⟨_,distinct hn⟩,hn⟩

structure Aligned (A : Phases T) (B : Phases U) (e : T.Character ≃ₜ U.Character) : Prop where
  preserves : MeasurePreserving e T.phaseMeasure U.phaseMeasure
  words (x : T.Character) : signature T x = signature U (e x)
  tube (x : T.Character) {k : ℕ} (v : Fin k → C.Token)
      (z : ComplexTimes k) (hz : z ∈ orderedTube k) (s : SpatialPoints k) :
    wave A x v z s = wave B (e x) v z s
  surface (x : T.Character) {k : ℕ} (v : Fin k → C.Token) (f : JointTest k) :
    (A.source x).surface k (fields T v) f = (B.source (e x)).surface k (fields U v) f
  wightman (x : T.Character) {k : ℕ} (v : Fin k → C.Token) (f : Fin k → TestFunction) :
    (A.phaseTheory x).2.fields.vacuumExpectation (fields T v) f =
      (B.phaseTheory (e x)).2.fields.vacuumExpectation (fields U v) f

theorem Aligned.average {A : Phases T} {B : Phases U} {e : T.Character ≃ₜ U.Character}
    (l : Aligned A B e) (hT : T.Reconstructed) (hU : U.Reconstructed)
    (v : Fin n → C.Token) {q : Points n} (hq : q ∈ WilsonFamily.separated n) :
    T.correlation none (T.project ∘ v) q = U.correlation none (U.project ∘ v) q := by
  rw [← hT.mixture _ q hq,← hU.mixture _ q hq,← l.preserves.integral_comp
    e.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simpa only [signature_pack] using congrFun (l.words x) (pack C v q hq)

variable (A : Phases T) (B : Phases U) (a : SparseTube.Sampling δ) (d : Dense S)
    (hT : T.Reconstructed) (hU : U.Reconstructed) (t : Law D T) (u : Law D U)
include A B a d hT hU t u

theorem identify (h : Agree δ S T U) :
    ∃! e : T.Character ≃ₜ U.Character, Aligned A B e := by
  have := hT.normalized
  have := hU.normalized
  have := hT.fullSupport
  have := hU.fullSupport
  obtain ⟨e,⟨m,r⟩,unique⟩ := PhaseMoments.identify (reading_continuous δ S hT)
    (reading_continuous δ S hU) (separates A a d hT t) (separates B a d hU u)
    (same_moments t u h)
  refine ⟨e,⟨m,fun x => all_words A B a d (r x).symm hT hU,
    fun x _ v _ hz s => continuation A B a d (r x).symm v hz s,
    fun x _ v f => boundary A B a d (r x).symm v f,
    fun x _ v f => minkowski A B a d (r x).symm v f⟩,?_⟩
  intro e' l
  exact unique e' ⟨l.preserves,fun x => funext fun w => congrFun (l.words x).symm w.val⟩

theorem recover (h : Agree δ S T U) (v : Fin n → C.Token) {q : Points n}
    (hq : q ∈ WilsonFamily.separated n) :
    T.correlation none (T.project ∘ v) q = U.correlation none (U.project ∘ v) q := by
  obtain ⟨_,l,_⟩ := identify A B a d hT hU t u h
  exact l.average hT hU v hq

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.Agree
#print axioms WilsonPublicCheck.Sparse.same_moments
#print axioms WilsonPublicCheck.Sparse.Aligned
#print axioms WilsonPublicCheck.Sparse.Aligned.average
#print axioms WilsonPublicCheck.Sparse.identify
#print axioms WilsonPublicCheck.Sparse.recover
