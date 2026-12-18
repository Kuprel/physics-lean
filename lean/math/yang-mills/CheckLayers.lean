import CheckReadout

/-!
# Exact resolution of the measured energy variance

The first term uses only the two translated normalized marks at a
chosen level. Each subsequent term is a mixed conditional covariance
from one transition. The latter terms may have either sign.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

open YangMills.PerturbativeMatching YangMills.Wilson Mirror Reflected
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : YM.Family g.core}

variable (N p i : ℕ) {m : ℕ} {d : ℕ} (u : C.Makes) (v : C.label d)
  (L : ℂ →L[ℝ] ℝ) (a : C.ref d ≤ m) (b : m ≤ N)

def coarseDelta :=
  transported N p m u v L (tick (i+1)) a b - transported N p m u v L (tick i) a b

theorem coarse_delta :
    (coarse u.wilson N p m b).op (rawDelta N p i v L) = coarseDelta N p i u v L a b := by
  rw [rawDelta,map_sub,placed_marker N p m u v L _ a b,placed_marker N p m u v L _ a b]
  rfl

theorem coarse_reflected (F : C(Config g.core (C.side N p),ℝ)) :
    (coarse u.wilson N p m b).op (F.comp (reflectMap g.core _)) =
      ((coarse u.wilson N p m b).op F).comp (reflectMap g.core _) := by
  simpa only [place,smul_zero,map_zero] using!
    coarse_pull u.wilson N p m b (YM.Signed.mirror YangMills.timeAxis) 0 F

def reflectedMark :=
  let Z := coarseDelta N p i u v L a b
  (state u.wilson N p m b).variance.pair Z (Z.comp (reflectMap g.core _))

def correction :=
  let F := rawDelta N p i v L
  residue u.wilson N p F (F.comp (reflectMap g.core _))

theorem component_split :
    pairAt u N p (rawDelta N p i v L) = reflectedMark N p i u v L a b +
      ∑ j ∈ Finset.Ico m N, correction N p i u v L j := by
  rw [pairAt,covariance_split u.wilson N p m b,coarse_reflected N p u b,
    coarse_delta N p i u v L a b]
  rfl

def bulk (a : C.ref d ≤ m) (b : m ≤ N) :=
  reflectedMark N p i u v Complex.reCLM a b + reflectedMark N p i u v Complex.imCLM a b

def layerError (j : ℕ) :=
  correction N p i u v Complex.reCLM j + correction N p i u v Complex.imCLM j

theorem native_split :
    nativeReading N p i v u = bulk N p i u v a b +
      ∑ j ∈ Finset.Ico m N, layerError N p i u v j := by
  rw [nativeReading,component_split N p i u v _ a b,component_split N p i u v _ a b,
    bulk]
  simp only [layerError,Finset.sum_add_distrib]
  ring

/-- This expression needs one step of the actual kernel and the
normalized mark on the finer of its two levels. -/
def localCorrection (j : ℕ) (hj : C.ref d ≤ j) (t : j < N) :=
  let Z := coarseDelta N p i u v L (hj.trans j.le_succ) t
  let W := Z.comp (reflectMap g.core _)
  let T := channel u.wilson N p j t
  (state u.wilson N p j t.le).mean (T.remainder Z W)

theorem correction_eq (j : ℕ) (hj : C.ref d ≤ j) (t : j < N) :
    correction N p i u v L j = localCorrection N p i u v L j hj t := by
  let F := rawDelta N p i v L
  let Q := (coarse u.wilson N p (j+1) t).op
  let T := channel u.wilson N p j t
  unfold correction residue MarkovAverage.layer
  rw [dif_pos t]
  change T.error.pair (Q F) (Q (F.comp (reflectMap g.core _))) = _
  unfold Q F
  rw [coarse_reflected N p u t,coarse_delta N p i u v L (hj.trans j.le_succ) t]
  rfl

/-- The sign of the mixed term matters. We use no positivity
assumption about the reflected pair in the effective measure. -/
theorem correction_difference (j : ℕ) (hj : C.ref d ≤ j) (t : j < N) :
    correction N p i u v L j =
      reflectedMark N p i u v L (hj.trans j.le_succ) t - reflectedMark N p i u v L hj t.le := by
  have y := component_split N p i u v L hj t.le
  have x := component_split N p i u v L (hj.trans j.le_succ) t
  rw [Finset.sum_eq_sum_Ico_succ_bot t] at y
  linarith only [x,y]

theorem error_variation :
    ∑ j ∈ Finset.Ico m N, |layerError N p i u v j| ≤
      (let F := rawDelta N p i v Complex.reCLM
       let H := F.comp (reflectMap g.core _)
       let E := (coarse u.wilson N p m b).error
       √(E.pair F F) * √(E.pair H H)) +
      (let F := rawDelta N p i v Complex.imCLM
       let H := F.comp (reflectMap g.core _)
       let E := (coarse u.wilson N p m b).error
       √(E.pair F F) * √(E.pair H H)) := by
  apply le_trans (Finset.sum_le_sum (s := Finset.Ico m N) fun j _ =>
    abs_add_le (correction N p i u v Complex.reCLM j) (correction N p i u v Complex.imCLM j))
  rw [Finset.sum_add_distrib]
  exact add_le_add (residue_bound u.wilson N p m b _ _) (residue_bound u.wilson N p m b _ _)

variable {K : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel K)

/-- One set of microscopic data simultaneously works at every permitted
scale and every admissible separation. -/
theorem matched_split :
    ∃ C : YM.Family K.val.core, wilsonFamily C = M.run.family ∧
      ∃ u : C.Makes, ∃ v : C.label 4, ∀ᶠ x in latticeLimit,
      ∀ i, i ≤ M.room x → ∀ m, ∀ a : C.ref 4 ≤ m, ∀ b : m ≤ x.2,
        M.reading x i = bulk x.2 (M.data.periods x.1) i u v a b +
          ∑ j ∈ Finset.Ico m x.2, layerError x.2 (M.data.periods x.1) i u v j := by
  obtain ⟨C,e,u,v,q⟩ := matched_readout M
  refine ⟨C,e,u,v,?_⟩
  filter_upwards [q] with x h
  intro i hi m a b
  exact (h i hi).trans (native_split x.2 _ i u v a b)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.native_split
#print axioms WilsonPublicCheck.Blocking.correction_eq
#print axioms WilsonPublicCheck.Blocking.error_variation
#print axioms WilsonPublicCheck.Blocking.matched_split
