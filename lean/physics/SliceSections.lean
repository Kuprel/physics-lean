import math.SliceSections
import physics.SliceField

/-!
# Sections of spacetime tests

The temporal decay and the bound for the spatial profile are paid
for by a single fourth-order weight. A field insertion paired with
an arbitrary element of the state algebra has continuous sections.
-/
namespace Theory.SliceSections
open QuarticLattice SliceMoments SliceField
open BulkDistribution (Test Plane coord weight wp size size_pos)
open BulkState (algebra state)
open SmearFourth (Weak E)
open Filter Topology
noncomputable section
variable {n : ℕ} {t : ℝ}

variable (ht : Weak t)

def insert (f : Test) (s : ℝ) := field ht s (sectionAt s f)

theorem zero (f : Test) (s : ℝ) (h : ∀ x : ℝ, f (s,x) = 0) : insert ht f s = 0 := by
  have e : sectionAt s f = 0 := by ext x; rw [apply,h,mul_zero]; rfl
  rw [insert,e,map_zero]

theorem continuous_state (a : algebra ht) (f : Test) :
    Continuous (fun s => state ht (insert ht f s * a)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  simp only [← map_sub, ← sub_mul]
  exact small ht (BulkDistribution.Bounded.const ht a) s continuous_id (continuous_time f)

theorem converge (f : Test) (a : algebra ht) {i : Times} {s : ℝ}
    (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s)) :
    Tendsto (fun n => E t (fun x : Space n =>
      (spacing n * ∑ j, f (coord (i n), coord j) * x (i n,j)) * a.val n x)) limit
      (𝓝 (state ht (insert ht f s * a))) := by
  let g := fun n => sectionAt (coord (i n)) f
  have d : Tendsto (fun n => ‖g n - sectionAt s f‖) limit (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((continuous_time f).tendsto s).comp hi)
  have b (n : ℕ) : Bound ‖g n - sectionAt s f‖ (samples f i n - sample (sectionAt s f) n) := by
    have e : samples f i n - sample (sectionAt s f) n = sample (g n - sectionAt s f) n := by
      funext j
      simp [samples, sample, g, mul_sub]
    rw [e]
    exact bounded _ n
  have h := both ht (all f i) i hi (sectionAt s f) d (Eventually.of_forall b) a
  rw [insert, ← h]
  apply (BulkState.tendsto ht _).congr
  intro n
  change E t (fun x => (atRow ht i (all f i)).val n x * a.val n x) = _
  simp only [read_row, SliceEnergy.row, samples, sample, read]

end
end Theory.SliceSections
