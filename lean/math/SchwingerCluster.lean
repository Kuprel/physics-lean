import math.SchwingerBlocks

/-!
# Clustering along every Euclidean direction

Translate two compact groups to opposite sides of a reflection plane.
The centered transfer estimate gives exponential decay for these groups.
For unrestricted Schwartz tests only convergence is asserted.
-/
namespace Theory.SchwingerCluster
open Filter Topology Finset
open BulkDistribution (Plane Test)

open PlaneReflection (reflect)

open FieldProducts (Packet)
open GreenLimit (Rotation)
open FreeKernel (act pull)
open SchwingerGrowth (Points Joint tensor sample)
open SchwingerBlocks (pair Reads)
open SchwingerApprox (Sums Local)
open SchwingerFunctions (value)
noncomputable section
variable {k l : ℕ} {t : ℝ}

theorem support (f : Fin k → Test) (p : ∀ i, HasCompactSupport (fun z => f i z)) :
    ∃ r : ℝ, ∀ i z, f i z ≠ 0 → |z.1| ≤ r := by
  choose b h using fun i => (Metric.isBounded_iff_subset_closedBall 0).mp
    ((show IsCompact (tsupport (fun z => f i z)) from p i).isBounded)
  obtain ⟨r,v⟩ := Finite.bddAbove_range b
  refine ⟨r,fun i z a => ?_⟩
  have u := h i (subset_tsupport (fun z => f i z) (show z ∈ Function.support _ from a))
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at u
  exact (le_max_left _ _).trans (u.trans (v (Set.mem_range_self i)))

theorem future {r : ℝ} {f : Test} (h : ∀ z, f z ≠ 0 → |z.1| ≤ r) :
    BulkPackets.Slab (BulkTransport.translate (r,0) f) ∧ BulkPackets.Slab (reflect (BulkTransport.translate (-r,0) f)) := by
  obtain ⟨N,n⟩ := exists_nat_gt (2*r)
  constructor
  · refine ⟨N,fun z p => ?_⟩
    have a : |z.1-r| ≤ r := h (z - (r,0)) p
    rw [abs_le] at a
    constructor <;> linarith
  refine ⟨N,fun z p => ?_⟩
  have a : |-z.1 - -r| ≤ r := h ((-z.1,z.2) - (-r,0)) p
  rw [abs_le] at a
  constructor <;> linarith

variable {R : Rotation} {F U : Points k → ℝ} {G V : Points l → ℝ}

def Clusters (t : ℝ) (R : Rotation) (F : Points k → ℝ) (G : Points l → ℝ) :=
  ∃ a b : ℝ, ∃ c : ℝ → ℝ, Reads t F a ∧ Reads t G b ∧
    (∀ s, Reads t (pair F G id (act R (s,0))) (c s)) ∧ Tendsto c atTop (𝓝 (a*b))

theorem Clusters.left (h : Clusters t R F G) (u : Clusters t R U G) :
    Clusters t R (fun x => F x + U x) G := by
  obtain ⟨a,b,c,p,q,w,z⟩ := h
  obtain ⟨d,e,f,m,n,x,y⟩ := u
  obtain rfl : b = e := tendsto_nhds_unique q n
  refine ⟨a+d,b,fun s => c s + f s,p.add m,q,fun s => ?_,by rw [add_mul]; exact z.add y⟩
  rw [SchwingerBlocks.add_first]
  exact (w s).add (x s)

theorem Clusters.right (h : Clusters t R F G) (v : Clusters t R F V) :
    Clusters t R F (fun x => G x + V x) := by
  obtain ⟨a,b,c,p,q,w,z⟩ := h
  obtain ⟨d,e,f,m,n,x,y⟩ := v
  obtain rfl : a = d := tendsto_nhds_unique p m
  refine ⟨a,b+e,fun s => c s + f s,p,q.add n,fun s => ?_,by rw [mul_add]; exact z.add y⟩
  rw [SchwingerBlocks.add_second]
  exact (w s).add (x s)

theorem Clusters.first (h : Clusters t R F G) (r : ℝ) :
    Clusters t R (fun x => r*F x) G := by
  obtain ⟨a,b,c,p,q,w,z⟩ := h
  refine ⟨r*a,b,fun s => r*c s,p.scale r,q,fun s => ?_,by rw [mul_assoc]; exact z.const_mul _⟩
  rw [SchwingerBlocks.scale_first]
  exact (w s).scale r

theorem Clusters.second (h : Clusters t R F G) (r : ℝ) :
    Clusters t R F (fun x => r*G x) := by
  obtain ⟨a,b,c,p,q,w,z⟩ := h
  refine ⟨a,r*b,fun s => r*c s,p,q.scale r,fun s => ?_,by
    rw [mul_left_comm a]; exact z.const_mul _⟩
  rw [SchwingerBlocks.scale_second]
  exact (w s).scale r

end
end Theory.SchwingerCluster
