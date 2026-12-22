import math.RegionLimit
import math.FieldProducts

/-!
# Independence of the exterior for signed products

Polarize inside a subspace of the actual bulk algebra. The radius is
uniform in the mesh and both exterior interactions. No positivity or
ordering of the supports of the individual fields is required.
-/
namespace Theory.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open QuarticTori (sizes)
open SchwingerLimit (along)

noncomputable section

def Compact (f : Test) := HasCompactSupport (fun z => f z)

end
end Theory.RegionProducts

/-!
# Removing the compact support requirement uniformly in the region
-/
namespace Theory.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology

noncomputable section

open MassiveGreen
open PolynomialComparison (X form)
variable {n : ℕ} {w : Site n → ℝ} {M δ : ℝ}

def front (f : Test) (r : ℝ) (n : ℕ) (i : Site n) :=
  if radius i ≤ r then BulkDistribution.part f i else 0

def rest (f : Test) (r : ℝ) (n : ℕ) (i : Site n) :=
  if radius i ≤ r then 0 else BulkDistribution.part f i

theorem sample {f g : Site n → ℝ} (a : Sample M f) (p : 0 ≤ g) (q : g ≤ f) : Sample M g :=
  ⟨p,fun i => (q i).trans (a.cell i),(sum_le_sum fun i _ => q i).trans a.total⟩

theorem front_bound (f : Test) (r : ℝ) (n : ℕ) : Sample (16*size f) (front f r n) := by
  have p := (samplePart f n).pos
  apply sample (samplePart f n)
  · intro i; unfold front; split; exacts [p i,le_rfl]
  intro i; unfold front; split; exacts [le_rfl,p i]

theorem rest_bound (f : Test) (r : ℝ) (n : ℕ) : Sample (16*size f) (rest f r n) := by
  have p := (samplePart f n).pos
  apply sample (samplePart f n)
  · intro i; unfold rest; split; exacts [le_rfl,p i]
  intro i; unfold rest; split; exacts [p i,le_rfl]

theorem tiny (f : Test) (p : 0 < δ) :
    ∃ r : ℝ, ∀ {n : ℕ} (i : Site n), rest f r n i ≤ δ^2 * spacing n^2 := by
  obtain ⟨r,u⟩ := BulkTransport.far f (sq_pos_of_pos p)
  refine ⟨2*r,?_⟩
  intro n i
  unfold rest
  split
  · positivity
  next b =>
    have a : r < ‖point i‖ := by
      rw [radial] at b
      rw [point,Prod.norm_def,norm_eq_abs,norm_eq_abs]
      exact lt_of_not_ge (fun v => b (by linarith only [(max_le_iff.mp v).1,(max_le_iff.mp v).2]))
    unfold BulkDistribution.part BulkDistribution.coeff
    apply max_le _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (u _ a)) (sq_nonneg _)

end
end Theory.RegionProducts

/-!
# Replacing the full torus by any growing interaction region

The observation, state and weak coupling are those used in the
Hamiltonian construction. The interaction can grow in any shape and
at any speed. The filter choosing the bulk state stays fixed.
-/
namespace Theory.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology

noncomputable section
variable {t : ℝ}
open QuarticTori (sizes)
open SchwingerLimit (along)

def whole (n : ℕ) (_ : Site n) := spacing n ^ 2

theorem every (n : ℕ) : Region (whole n) :=
  ⟨fun _ => sq_nonneg _,fun _ => le_rfl⟩

def Growing (w : ∀ n, Site n → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ᶠ n in along QuarticTori.sizes,
    ∀ i, radius i ≤ R → w n i = spacing n ^ 2

variable {w : ∀ n, Site n → ℝ}

def moment {n : ℕ} {w : Site n → ℝ} (hw : Region w) (t : ℝ)
    {I : Type} (s : Finset I) (f : I → Test) :=
  mean (law n 1) (ShellEstimates.V hw.pos)
    (fun x => ∏ i ∈ s, PolynomialComparison.X (BulkDistribution.coeff (f i)) x) t

end
end Theory.RegionProducts
