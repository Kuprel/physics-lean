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

attribute [local instance] prior_left prior_right

open YangMills.PerturbativeMatching YangMills.Wilson Mirror Reflected
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : YM.Family g.core}

variable (N p i : ℕ) {m : ℕ} {d : ℕ} (u : C.Makes) (v : C.label d)
  (L : ℂ →L[ℝ] ℝ) (a : C.ref d ≤ m) (b : m ≤ N)

theorem coarse_reflected (F : C(Config g.core (C.side N p),ℝ)) :
    (coarse u.wilson N p m b).op (F.comp (reflectMap g.core _)) =
      ((coarse u.wilson N p m b).op F).comp (reflectMap g.core _) := by
  simpa only [place,smul_zero,map_zero] using!
    coarse_pull u.wilson N p m b (YM.Signed.mirror YangMills.timeAxis) 0 F

def correction :=
  let F := rawDelta N p i v L
  residue u.wilson N p F (F.comp (reflectMap g.core _))

def layerError (j : ℕ) :=
  correction N p i u v Complex.reCLM j + correction N p i u v Complex.imCLM j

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

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.error_variation
