import math.ScalarBranches
import math.ProductModes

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

def Equations (B H : Field) (p : Point) :=
  box B p - 4/5 * H p = 0 ∧ box H p - 32 * H p - 80 * internal B p = 0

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

structure Label where
  outer : Three
  inner : Five
  radial : ℕ
  branch : Branch
  min : 2 ≤ deg5 inner
deriving DecidableEq

def k (i : Label) := deg5 i.inner
def dimension (i : Label) := k i + offset i.branch
def energy (i : Label) := 2*i.radial + deg3 i.outer + dimension i
def charge (i : Label) := i.inner.1

def scalar (i : Label) := wave i.outer i.inner (dimension i) i.radial
def potentialField (i : Label) (p : Point) := potentialPart i.branch * scalar i p
def metricField (i : Label) (p : Point) := metricPart (k i) i.branch * scalar i p

theorem indices (i : Label) : 2 ≤ k i ∧ k i ≤ dimension i ∧ dimension i ≤ energy i :=
  ⟨i.min,Nat.le_add_right _ _,Nat.le_add_left _ _⟩

theorem indicial (i : Label) :
    (dimension i:ℝ) * (dimension i - 4 : ℝ) = mass (k i) i.branch := by
  rw [dimension,Nat.cast_add,mass_dimension]

theorem positive (i : Label) : 0 < left 4 (dimension i) := by
  have a : (2:ℝ) ≤ dimension i :=
    by exact_mod_cast ((indices i).1.trans (indices i).2.1)
  unfold left
  linarith

theorem solutions (i : Label) {p : Point} (hp : Inside p) :
    Equations (potentialField i) (metricField i) p :=
  solve (polarization (k i) i.branch) (scalar i) p
    (box_wave _ _ _ _ (indicial i) (positive i) _ hp)
    (internal_wave _ _ _ _ hp)

theorem normalizable (i : Label) :
    Normalizable 4 (mode 4 (deg3 i.outer) (dimension i) i.radial) :=
  (mode_normalizable _ _ _ (by unfold right; positivity) _).mpr (positive i)

theorem leading (i : Label) :
    Tendsto (fun x => mode 4 (deg3 i.outer) (dimension i) i.radial x /
      x^((dimension i:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 1) := mode_boundary _ _ _ _

end
end Theory.KaluzaKlein
