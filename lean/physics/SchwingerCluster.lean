import math.SchwingerCluster
import physics.SchwingerBlocks

/-!
# Clustering along every Euclidean direction

Translate two compact groups to opposite sides of a reflection plane.
The centered transfer estimate gives exponential decay for these groups.
For unrestricted Schwartz tests only convergence is asserted.
-/
namespace Theory.SchwingerCluster
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open PlaneReflection (reflect)
open SmearFourth (Weak)
open FieldProducts (Packet obs back shifted)
open GreenLimit (Rotation)
open FreeKernel (act pull)
open SchwingerGrowth (Points Joint tensor sample)
open SchwingerBlocks (pair Reads)
open SchwingerApprox (Sums Local)
open SchwingerFunctions (value)
noncomputable section
variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def word (f : Fin k → Test) := ∏ i, Φ ht (f i)

def corr (f : Fin k → Test) (g : Fin l → Test) (a : Plane) :=
  state ht (word ht f * word ht (fun j => BulkTransport.translate a (g j)))

theorem translate_both (f : Fin k → Test) (g : Fin l → Test) (a : Plane) :
    state ht (word ht (fun i => BulkTransport.translate a (f i)) * word ht (fun j => BulkTransport.translate a (g j))) =
      state ht (word ht f * word ht g) := by
  have e := BulkTransport.invariant ht univ (Sum.elim f g) a
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at e
  exact e

theorem temporal (f : Fin k → Test) (g : Fin l → Test)
    (p : ∀ i, HasCompactSupport (fun z => f i z)) (q : ∀ i, HasCompactSupport (fun z => g i z)) :
    Tendsto (fun s : ℝ => corr ht f g (s,0)) atTop
      (𝓝 (state ht (word ht f) * state ht (word ht g))) := by
  obtain ⟨r,a⟩ := support f p
  obtain ⟨w,b⟩ := support g q
  let u : Packet := ⟨k,fun i => reflect (BulkTransport.translate (-r,0) (f i)),fun i => (future (a i)).2⟩
  let v : Packet := ⟨l,fun i => BulkTransport.translate (w,0) (g i),fun i => (future (b i)).1⟩
  have left : state ht (obs ht u) = state ht (word ht f) :=
    (PlaneReflection.flip_invariant ht univ (fun i => BulkTransport.translate (-r,0) (f i))).trans
      (BulkTransport.invariant ht univ f (-r,0))
  have right : state ht (obs ht v) = state ht (word ht g) :=
    BulkTransport.invariant ht univ g (w,0)
  have flip (i : Fin k) : reflect (u.f i) = BulkTransport.translate (-r,0) (f i) := by
    ext z
    change BulkTransport.translate (-r,0) (f i) (- -z.1,z.2) = _
    rw [neg_neg]
  have plus (s : ℝ) (i : Fin l) : BulkTransport.translate (s + (-r-w),0) (v.f i) =
      BulkTransport.translate (-r,0) (BulkTransport.translate (s,0) (g i)) := by
    ext z
    change g i (z - (s+(-r-w),0) - (w,0)) = g i (z - (-r,0) - (s,0))
    congr 1
    ext <;> simp; ring
  have joint (s : ℝ) :
      state ht (back ht u * shifted ht v (s+(-r-w))) = corr ht f g (s,0) := by
    simp only [back,shifted,flip,plus]
    exact translate_both ht f (fun i => BulkTransport.translate (s,0) (g i)) (-r,0)
  let A := ScalarTransfer.build ht
  obtain ⟨_,_,_,_,h,_⟩ := FieldProducts.continuation A u v
  have z : Tendsto (fun s : ℝ => s+(-r-w)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e : Tendsto (fun s : ℝ => Real.exp (-(s+(-r-w))/16)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (z.atTop_div_const (by norm_num : (0:ℝ) < 16)))
  have d := (e.mul_const ‖FieldProducts.vector A v‖).const_mul ‖FieldProducts.vector A u‖
  rw [zero_mul,mul_zero] at d
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ d
  filter_upwards [z.eventually (eventually_ge_atTop 0)] with s hs
  rw [Real.dist_eq,← joint,← left,← right]
  exact h _ hs
include hs in
theorem direction (R : Rotation) (f : Fin k → Test) (g : Fin l → Test)
    (p : ∀ i, HasCompactSupport (fun z => f i z)) (q : ∀ i, HasCompactSupport (fun z => g i z)) :
    Tendsto (fun s : ℝ => corr ht f g (act R (s,0))) atTop
      (𝓝 (state ht (word ht f) * state ht (word ht g))) := by
  have c := temporal ht (fun i => pull R (f i)) (fun i => pull R (g i))
    (fun i => (p i).comp_homeomorph (act R).toHomeomorph)
    (fun i => (q i).comp_homeomorph (act R).toHomeomorph)
  unfold word at c
  rw [BulkRotation.invariant ht hs univ f R,BulkRotation.invariant ht hs univ g R] at c
  refine c.congr fun s => ?_
  have e (j : Fin l) : BulkTransport.translate (s,0) (pull R (g j)) =
      pull R (BulkTransport.translate (act R (s,0)) (g j)) := by
    ext z
    change g j (act R (z-(s,0))) = g j (act R z - act R (s,0))
    rw [map_sub]
  simp only [corr,word,e]
  have a := BulkRotation.invariant ht hs univ (Sum.elim f
    (fun j => BulkTransport.translate (act R (s,0)) (g j))) R
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at a
  exact a

variable {R : Rotation} {F U : Points k → ℝ} {G V : Points l → ℝ}

include ht hs in
theorem compact (R : Rotation) (p : Sums Local F) (q : Sums Local G) :
    Clusters t R F G := by
  induction p with
  | add _ _ a b => exact Clusters.left a b
  | scale r _ a => exact Clusters.first a r
  | pure f h =>
    induction q with
    | add _ _ a b => exact Clusters.right a b
    | scale r _ a => exact Clusters.second a r
    | pure g u =>
      let v (i : Fin k) : Test := (h i).2.toSchwartzMap (h i).1
      let w (i : Fin l) : Test := (u i).2.toSchwartzMap (u i).1
      exact ⟨_,_,_,SchwingerBlocks.pure ht hs v,SchwingerBlocks.pure ht hs w,
        fun s => SchwingerBlocks.pure_pair ht hs v w (act R (s,0)),
        direction ht hs R v w (fun i => (h i).2) (fun i => (u i).2)⟩

/-- The two groups may contain arbitrary joint tests. In particular
no ordering, sign or support restrictions are needed for this limit. -/
theorem cluster (R : Rotation) (P : Joint k) (Q : Joint l) :
    Tendsto (fun s : ℝ => value t (pair P Q id (act R (s,0)))) atTop
      (𝓝 (SchwingerFunctions.distribution ht hs k P * SchwingerFunctions.distribution ht hs l Q)) := by
  obtain ⟨f,u,h⟩ := SchwingerBlocks.choose P
  obtain ⟨g,v,j⟩ := SchwingerBlocks.choose Q
  choose a b c A B C D using fun m => compact ht hs R (h m) (j m)
  have w := (SchwingerBlocks.passes ht u A).mul (SchwingerBlocks.passes ht v B)
  obtain ⟨e,p,z⟩ := SchwingerBlocks.errors ht u v
  have y (s) := SchwingerBlocks.paired ht u v (L := id) (fun _ => rfl) (act R (s,0))
    (fun m => C m s)
  refine Metric.tendsto_nhds.mpr fun ε r => ?_
  obtain ⟨m,d,bm⟩ := ((p.eventually (gt_mem_nhds (half_pos (half_pos r)))).and
    (Metric.tendsto_nhds.mp w _ (half_pos r))).exists
  filter_upwards [Metric.tendsto_nhds.mp (D m) _ (half_pos (half_pos r))] with s k
  have er := le_of_tendsto (Tendsto.dist (y s).1 (C m s)) (z m id (fun _ => rfl) _)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add
    ((dist_triangle _ _ _).trans_lt ((add_lt_add (er.trans_lt d) k).trans_eq (add_halves (ε/2))))
    bm).trans_eq (add_halves ε))

end
end Theory.SchwingerCluster
