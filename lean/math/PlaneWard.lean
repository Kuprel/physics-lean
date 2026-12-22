import math.PlaneAction
import math.SchwartzVariation
import math.SliceSmooth
import math.BulkRotation

/-!
# Ward identities for scalar distributions on the plane

Differentiate rotations or boosts directly on spacetime tests. The
ordinary interacting state satisfies the rotational identity. Conversely
the infinitesimal identity implies covariance for the entire flow.
-/
namespace Theory.PlaneWard
open BulkDistribution (Plane Test)

open SliceSmooth (time space)
open PlaneAction
open Filter Topology Finset
noncomputable section
variable {k : ℕ} {t : ℝ}

def X : Test →L[ℝ] Test := SchwartzMap.smulLeftCLM ℝ (fun z : Plane => z.2)
def T : Test →L[ℝ] Test := SchwartzMap.smulLeftCLM ℝ (fun z : Plane => z.1)

theorem X_read (f : Test) (z : Plane) : X f z = z.2 * f z :=
  SchwartzMap.smulLeftCLM_apply_apply (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth _ _

theorem T_read (f : Test) (z : Plane) : T f z = z.1 * f z :=
  SchwartzMap.smulLeftCLM_apply_apply (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth _ _

def generator (G : Flow) : Test →L[ℝ] Test :=
  X.comp time + G.sign • T.comp space

theorem gen (G : Flow) (f : Test) : generator G f = X (time f) + G.sign • T (space f) := rfl

theorem read (G : Flow) (f : Test) (z : Plane) :
    generator G f z = fderiv ℝ f z (G.J z) := by
  have e : G.J z = z.2 • ((1,0) : Plane) + G.sign • (z.1 • ((0,1) : Plane)) := by
    ext <;> simp [Flow.J]
  rw [e,map_add,map_smul,map_smul,map_smul]
  change X (time f) z + G.sign * T (space f) z = _
  rw [X_read,T_read]
  rfl

theorem point (G : Flow) (f : Test) (z : Plane) (a : ℝ) :
    HasDerivAt (fun b => G.pull b f z) (G.pull a (generator G f) z) a := by
  rw [G.read,read]
  exact (f.hasFDerivAt _).comp_hasDerivAt a (G.velocity z a)

theorem intertwine (G : Flow) (f : Test) (a : ℝ) :
    G.pull a (generator G f) = generator G (G.pull a f) := by
  ext z
  have e := (point G f z a).scomp_of_eq (0:ℝ) ((hasDerivAt_id' 0).const_add a) (add_zero a).symm
  have j := point G (G.pull a f) z 0
  rw [G.pull_zero] at j
  simp only [Function.comp_def,one_smul,G.pull_add] at e
  exact e.unique j

theorem slope (G : Flow) (f : Test) (a : ℝ) :
    Tendsto (SchwartzSlope.slope (fun b => G.pull b f) a) (𝓝[≠] 0)
      (𝓝 (generator G (G.pull a f))) := by
  rw [← intertwine]
  exact SchwartzSlope.tendsto (G.continuous _) (point G f) a

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Test) E

def vary (G : Flow) (a : ℝ) (F : Fin k → Test) := fun i => G.pull a (F i)

def variation (G : Flow) (M : Form k E) (F : Fin k → Test) :=
  ∑ i, M (Function.update F i (generator G (F i)))

theorem derivative (G : Flow) (M : Form k E) (F : Fin k → Test) (a : ℝ) :
    HasDerivAt (fun b => M (vary G b F)) (variation G M (vary G a F)) a :=
  SchwartzVariation.rule M (F := fun b => vary G b F) (D := fun i => generator G (G.pull a (F i)))
    (continuous_pi fun i => G.continuous (F i)) (fun i => slope G (F i) a)

theorem equivalence (G : Flow) (M : Form k E) :
    (∀ F a, M (vary G a F) = M F) ↔ (∀ F, variation G M F = 0) := by
  have z (F : Fin k → Test) : vary G 0 F = F := funext fun i => G.pull_zero _
  constructor
  · intro h F
    have a := derivative G M F 0
    rw [z] at a
    have e : (fun b => M (vary G b F)) = fun _ => M F := funext (h F)
    rw [e] at a
    exact a.unique (hasDerivAt_const _ _)
  intro h F a
  have q (s : ℝ) : HasDerivAt (fun b => M (vary G b F)) 0 s := by
    rw [← h (vary G s F)]
    exact derivative G M F s
  exact (is_const_of_deriv_eq_zero (fun s => (q s).differentiableAt)
    (fun s => (q s).deriv) a 0).trans (congrArg M (z F))

end
end Theory.PlaneWard
