import math.CoupledWaves
import physics.ScalarBranches

/-!
# Both fields of a linearized scalar mode

The system below is the coupled scalar subsystem of the linearized
equations, with unit radii. In these conventions internal is minus the
five-sphere Laplacian. No physical state space is assumed here.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal Set Filter Topology

theorem solve {k μ : ℝ} {B H : ℂ} (e : Mixed k μ B H) (f : Field) (p : Point)
    (u : box f p = (μ - (eigen 2 k:ℂ)) * f p)
    (v : internal f p = eigen 2 k * f p) :
    Equations (fun x => B * f x) (fun x => H * f x) p := by
  rw [Equations,scalesBox _ _ _,scalesBox _ _ _,scalesInternal _ _ _,u,v]
  obtain ⟨a,b⟩ := e
  unfold firstResidual at a
  unfold secondResidual at b
  constructor
  · linear_combination f p * a
  · linear_combination f p * b

theorem solutions (i : Label) {p : Point} (hp : Inside p) :
    Equations (potentialField i) (metricField i) p :=
  solve (polarization (k i) i.branch) (scalar i) p
    (box_wave _ _ _ _ (indicial i) (positive i) _ hp)
    (internal_wave _ _ _ _ hp)

end
end Theory.KaluzaKlein
