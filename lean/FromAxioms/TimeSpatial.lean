import FromAxioms.TimeIdentification
import FromAxioms.SchwingerSpatial

/-!
# Spatial translations on all sharp vectors

In the ordered Euclidean space the spatial flow moves all the tests
in a tensor. Time localization carries this identity over to sharp
vectors. Holomorphic uniqueness extends it to complex times.
-/
namespace FromAxioms.TimeSpatial
open Filter Topology MeasureTheory
open SmearFourth (Weak)
open BulkDistribution (Test Plane)
open BulkPackets (Slab)
open SchwingerVectors (A)
open SchwingerSpace (space)
open SchwingerSpatial (momentumFlow spatial)
open SectionDecay (Times Tests q)
open TimeLayers (vector layer positive)
open SignalLimit (focus)
open SharpAnalytic (vec tube)
open FiniteTube (axis)
open SchwartzMoves (move)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} {hs : 2*t ≤ UniformClustering.radius}
variable (r : ℝ) (X : space ht hs)

def shift (F : Tests k) : Tests k := fun i => move (0,r) (F i)

theorem slide (F : Tests k) {s : Times k} {a : ℝ} (h : 0 < a) :
    shift r (focus s F a) = focus s (shift r F) a := by
  funext i
  ext z
  change focus s F a i (z-(0,r)) = _
  rw [focus,dif_pos h,SliceApprox.smooth_apply,focus,dif_pos h,SliceApprox.smooth_apply]
  simp only [Prod.fst_sub,sub_zero]
  rfl

private theorem transport {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Submodule ℂ E} (T : S ≃ₗᵢ[ℂ] S) (X : S) {u v : E} {x y : S}
    (h : u = x.val) (g : v = y.val) (a : T x = y) :
    ⟪(T X).val,v⟫_ℂ = ⟪X.val,u⟫_ℂ := by
  rw [h,g,← a]
  exact T.inner_map_map X x

theorem packet (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i)) (b : TimeEuclidean.Ordered F)
    (p : ∀ i, Slab (F i)) (j : ∀ i, Slab (shift r F i)) :
    ⟪((momentumFlow ht hs).U r X).val,FieldProducts.ket (A ht) ⟨k,shift r F,j⟩⟫_ℂ =
      ⟪X.val,FieldProducts.ket (A ht) ⟨k,F,p⟩⟫_ℂ := by
  let Q := (TimeResolved.pure_source F a b).choose
  have h := (TimeResolved.pure_source F a b).choose_spec
  have e (u : SchwingerGrowth.Points k) :
      (spatial r Q).val u = SchwingerGrowth.tensor (fun i => ⇑(shift r F i)) u := by
    change Q.val (u - fun _ => (0,r)) = _
    refine (h (u - fun _ => (0,r))).trans ?_
    unfold SchwingerGrowth.tensor
    exact Finset.prod_congr rfl (fun i _ => by rfl)
  have u := TimeResolved.read_pure ht hs F p Q h
  have v := TimeResolved.read_pure ht hs (shift r F) j (spatial r Q) e
  have d := SchwingerSpatial.on_test ht hs r Q
  have l := transport ((momentumFlow ht hs).U r) X u v d
  exact l

private theorem change_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y u v w z : E} (h : u = w) (e : v = z) (m : ⟪x,w⟫_ℂ = ⟪y,z⟫_ℂ) :
    ⟪x,u⟫_ℂ = ⟪y,v⟫_ℂ := by rw [h,e,m]

theorem sharp (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i))
    {s : Times k} (p : axis s ∈ tube k) :
    ⟪((momentumFlow ht hs).U r X).val,vec (A ht) (axis s) (q s (shift r F))⟫_ℂ =
      ⟪X.val,vec (A ht) (axis s) (q s F)⟫_ℂ := by
  have m : s ∈ positive k := fun i => (SharpWard.positive p i).le
  have e (G : Tests k) : vec (A ht) (axis s) (q s G) = vector (A ht) G s :=
    (TimePackets.on_axis _ G p).trans (Set.indicator_of_mem m _).symm
  refine change_right (x := ((momentumFlow ht hs).U r X).val) (y := X.val)
    (e (shift r F)) (e F) ?_
  have left := TimeResolved.limit ht ((momentumFlow ht hs).U r X).val (shift r F) p
  have right := TimeResolved.limit ht X.val F p
  refine tendsto_nhds_unique_of_eventuallyEq left right ?_
  filter_upwards [TimeResolved.small F p,self_mem_nhdsWithin] with u hu hv
  have f : 0 < u := hv
  have j : ∀ i, Slab (shift r (focus s F u) i) := by
    rw [slide r F f]
    exact TimeResolved.slab _ p f
  have d := congrArg (fun G : Tests k => ∫ v, vector (A ht) G v) (slide r F (s := s) f).symm
  have l := d.trans (TimePackets.integral (A ht) (FieldProducts.Packet.mk _ _ j))
  have z := TimeResolved.slab F p f
  have g := TimePackets.integral (A ht) (FieldProducts.Packet.mk _ _ z)
  have m := packet r X _ (TimeResolved.compact F a f) hu z j
  exact change_right l g m

theorem continuous : Continuous (shift (k := k) r) :=
  continuous_pi fun i => SchwartzMoves.joint.comp (f := fun F : Tests k => ((0,r),F i))
    (continuous_const.prodMk (continuous_apply i))

theorem at_time (F : Tests k) {s : Times k} (p : axis s ∈ tube k) :
    ⟪((momentumFlow ht hs).U r X).val,vec (A ht) (axis s) (q s (shift r F))⟫_ℂ =
      ⟪X.val,vec (A ht) (axis s) (q s F)⟫_ℂ := by
  let G : ℕ → Tests k := fun n i => PlaneFocus.truncate (F i) n
  have b : Tendsto G atTop (𝓝 F) := tendsto_pi_nhds.mpr fun i => PlaneFocus.tendsto (F i)
  have c : Continuous (fun f : Tests k => vec (A ht) (axis s) (q s f)) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    have a := SectionDecay.joint.comp (f := fun u : Tests k => (s,u))
      (continuous_const.prodMk continuous_id)
    have b : ContinuousAt (fun u => (axis s,q s u)) f := continuousAt_const.prodMk a.continuousAt
    have l := (SharpAnalytic.joint_vec (A ht) p (q s f)).comp
      (x := f) (f := fun u => (axis s,q s u)) b
    exact l
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner (((c.comp (continuous r)).tendsto F).comp b))
    (tendsto_const_nhds.inner ((c.tendsto F).comp b)) ?_
  exact Eventually.of_forall fun n => sharp r X (G n) (fun i => PlaneFocus.compact _ _) p

theorem analytic (F : Tests k) (s : Times k) :
    Set.EqOn (fun z => ⟪((momentumFlow ht hs).U r X).val,vec (A ht) z (q s (shift r F))⟫_ℂ)
      (fun z => ⟪X.val,vec (A ht) z (q s F)⟫_ℂ) (tube k) := by
  have left := TimeDensity.probe (A ht) ((momentumFlow ht hs).U r X).val (q s (shift r F))
  have right := TimeDensity.probe (A ht) X.val (q s F)
  refine SharpLine.vertical left right fun u p => ?_
  have e : shift r (TimeShift.tests (u-s) F) = TimeShift.tests (u-s) (shift r F) := by
    funext i
    ext z
    exact congrArg (F i) (sub_right_comm z (0,r) ((u-s) i,0))
  have h := at_time r X (TimeShift.tests (u-s) F) p
  have d (G : Tests k) : q u (TimeShift.tests (u-s) G) = q s G := by
    simpa only [show s+(u-s)=u by abel] using TimeShift.restrict (u-s) s G
  have a := (congrArg (q u) e).trans (d (shift r F))
  have l := congrArg (vec (A ht) (axis u)) a.symm
  have m := congrArg (vec (A ht) (axis u)) (d F).symm
  exact change_right l m h

end
end FromAxioms.TimeSpatial
