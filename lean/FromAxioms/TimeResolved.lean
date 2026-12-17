import FromAxioms.TimeOrdering
import FromAxioms.SignalTube

/-!
# Ordered Euclidean tests generate each sharp vector

Time bumps supported inside disjoint intervals form an approximate
identity. Each regularized packet is the vector of an ordered joint
test. Its limit against any fixed vector is the sharp vector.
-/
namespace FromAxioms.TimeResolved
open Filter Topology MeasureTheory Finset Complex
open SectionDecay (Times Tests Profiles q)
open TimeLayers (positive vector layer)
open SignalLimit (focus weight)
open SharpAnalytic (tube vec)
open FiniteTube (axis)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerSpace (space)
open SchwingerVectors (A K)
open BulkPackets (Slab)
open scoped InnerProductSpace ContDiff
noncomputable section
variable {k : ℕ} {t r : ℝ} {ht : Weak t} {s : Times k}

theorem order (h : axis s ∈ tube k) : StrictMono s := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ n => simpa [axis] using SignalTube.monotone h

theorem small (F : Tests k) (h : axis s ∈ tube k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), TimeEuclidean.Ordered (focus s F r) := by
  have e : ∀ᶠ u in 𝓝 s, axis u ∈ tube k :=
    (SharpRotation.axis_cont.tendsto s).eventually (SharpAnalytic.opened.eventually_mem h)
  obtain ⟨δ,p,d⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [Ioo_mem_nhdsGT p] with r hr
  intro x b
  let u : Times k := fun i => (x i).1
  have m : weight s hr.1 u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have a := b i
    rw [focus,dif_pos hr.1,SliceApprox.smooth_apply] at a
    exact left_ne_zero_of_mul a
  have c : axis u ∈ tube k := d ((SignalLimit.nearby m).trans_lt hr.2)
  exact ⟨SharpWard.positive c,order c⟩

theorem compact (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i)) (hr : 0 < r) :
    ∀ i, HasCompactSupport ⇑(focus s F r i) := by
  intro i
  refine PlaneFocus.Part.compact ?_ (a i)
  intro x b
  rw [focus,dif_pos hr,SliceApprox.smooth_apply] at b
  exact right_ne_zero_of_mul b

theorem slab (F : Tests k) (h : axis s ∈ tube k) (hr : 0 < r) :
    ∀ i, Slab (focus s F r i) := by
  intro i
  rw [focus,dif_pos hr]
  exact SliceApprox.slab _ (SharpWard.positive h i).le _

variable (ht) (hs : 2*t ≤ UniformClustering.radius)

theorem pure_source (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i))
    (b : TimeEuclidean.Ordered F) : ∃ P : SchwingerShift.source k,
      ∀ x, P.val x = tensor (fun i => ⇑(F i)) x := by
  let f := tensor (fun i => ⇑(F i))
  have c : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_univ_pi fun i => (a i).isCompact)
    intro x hx
    by_contra u
    exact hx (fun i _ => subset_tsupport _ (show F i (x i) ≠ 0 from
      fun z => u (prod_eq_zero (mem_univ i) z)))
  have d : ContDiff ℝ ∞ f := contDiff_prod
    (f := fun i : Fin k => fun x : Points k => F i (x i))
    fun i _ => ((F i).smooth ⊤).comp (by fun_prop)
  let P : Joint k := c.toSchwartzMap d
  have m : P ∈ SchwingerShift.source k := by
    intro x q
    by_contra u
    exact q (b x fun i z => u (prod_eq_zero (mem_univ i) z))
  exact ⟨⟨P,m⟩,fun _ => rfl⟩

theorem read_pure (F : Tests k) (p : ∀ i, Slab (F i)) (Q : SchwingerShift.source k)
    (h : ∀ x, Q.val x = tensor (fun i => ⇑(F i)) x) :
    FieldProducts.ket (A ht) ⟨k,F,p⟩ = (SchwingerSpace.insertTest ht hs k Q).val := by
  let f := tensor (fun i => ⇑(F i))
  have l : SchwingerVectors.Realizes ht Q.val (FieldProducts.ket (A ht) ⟨k,F,p⟩) := by
    refine ⟨fun _ => f,fun _ => FieldProducts.ket (A ht) ⟨k,F,p⟩,fun n x => ?_,
      fun _ => SchwingerVectors.Rep.word F p,tendsto_const_nhds⟩
    change |Q.val x-f x| ≤ _
    rw [h,show tensor (fun i => ⇑(F i)) x = f x from rfl,sub_self,abs_zero]
    exact mul_nonneg (SchwingerBlocks.dpos n).le (SchwingerBlocks.wpos x).le
  exact l.unique hs (SchwingerShift.represents_create ht hs Q)

theorem packet (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i))
    (b : TimeEuclidean.Ordered F) (p : ∀ i, Slab (F i)) :
    FieldProducts.ket (A ht) ⟨k,F,p⟩ ∈ space ht hs := by
  obtain ⟨Q,h⟩ := pure_source F a b
  rw [read_pure ht hs F p Q h]
  exact (SchwingerSpace.insertTest ht hs k Q).property

theorem extract (F : Tests k) (hr : 0 < r) (u : Times k) :
    vector (A ht) (focus s F r) u = weight s hr u • vector (A ht) F u := by
  by_cases b : u ∈ positive k
  · rw [vector,vector,Set.indicator_of_mem b,Set.indicator_of_mem b,layer,layer,
      ← Complex.coe_smul]
    apply SliceLinear.ket_smul
    rw [TimeLayers.raw ht _ b,TimeLayers.raw ht _ b]
    simp only [TimeLayers.product,TimeDisintegration.row,focus,dif_pos hr,
      SliceApprox.linear,Finset.prod_smul,weight]
  rw [vector,vector,Set.indicator_of_notMem b,Set.indicator_of_notMem b,smul_zero]

theorem cont (F : Tests k) (h : axis s ∈ tube k) :
    ContinuousAt (vector (A ht) F) s := by
  apply (TimeLayers.continuous (A ht) F).continuousAt.congr_of_eventuallyEq
  filter_upwards [(SharpRotation.axis_cont.tendsto s).eventually (SharpAnalytic.opened.eventually_mem h)]
    with u hu
  exact Set.indicator_of_mem (show u ∈ positive k from fun i => (SharpWard.positive hu i).le) _

theorem limit (x : K ht) (F : Tests k) (h : axis s ∈ tube k) :
    Tendsto (fun r => ⟪x,∫ u, vector (A ht) (focus s F r) u⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪x,vector (A ht) F s⟫_ℂ) := by
  let w := fun u => ⟪x,vector (A ht) F u⟫_ℂ
  have a : ContinuousAt w s := continuousAt_const.inner (cont ht F h)
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨δ,d,e⟩ := Metric.continuousAt_iff.mp a (ε/2) (half_pos p)
  filter_upwards [Ioo_mem_nhdsGT d] with r hr
  have b := TimeLayers.integrable (A ht) (slab F h hr.1)
  have m : (fun u => ⟪x,vector (A ht) (focus s F r) u⟫_ℂ) =
      fun u => weight s hr.1 u • w u := by
    funext u
    rw [extract ht F hr.1,← Complex.coe_smul,inner_smul_right,← Complex.coe_smul,smul_eq_mul]
  rw [← integral_inner b,m,dist_eq_norm]
  have v : Integrable (fun u => weight s hr.1 u • w u) volume := by
    rw [← m]
    exact b.const_inner x
  refine lt_of_le_of_lt (SignalLimit.average hr.1 v (s := s) fun u j => ?_) (half_lt_self p)
  rw [← dist_eq_norm]
  exact (e (j.trans_lt hr.2)).le

theorem resolved (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i)) (h : axis s ∈ tube k) :
    vec (A ht) (axis s) (q s F) ∈ space ht hs := by
  have p : s ∈ positive k := fun i => (SharpWard.positive h i).le
  rw [TimePackets.on_axis _ F h,← Set.indicator_of_mem p (layer (A ht) F)]
  refine TimeDensity.test (SchwingerSpace.core ht hs).isClosed_topologicalClosure fun x b => ?_
  refine tendsto_nhds_unique_of_eventuallyEq (limit ht x F h) tendsto_const_nhds ?_
  filter_upwards [small F h,self_mem_nhdsWithin] with r u hr
  have d : 0 < r := hr
  have e := packet ht hs _ (compact F a d) u (slab F h d)
  rw [TimePackets.integral _ (FieldProducts.Packet.mk _ _ (slab F h d))]
  exact (Submodule.mem_orthogonal' _ _).mp b _ e

end
end FromAxioms.TimeResolved
