import FromAxioms.SchwingerBlocks

/-!
# Clustering along every Euclidean direction

Translate two compact groups to opposite sides of a reflection plane.
The centered transfer estimate gives exponential decay for these groups.
For unrestricted Schwartz tests only convergence is asserted.
-/
namespace FromAxioms.SchwingerCluster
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
end FromAxioms.SchwingerCluster
