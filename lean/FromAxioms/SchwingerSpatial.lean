import FromAxioms.SchwingerClock

/-!
# Spatial translations on the reconstructed scalar Hilbert space

First pass simultaneous translations through the reflection form on
joint tests. A spatial displacement commutes with the reflection.
The induced isometries are strongly continuous on the whole space.
-/
namespace FromAxioms.SchwingerSpatial
open Filter Topology Finset
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (pair Fits W δ small dpos wpos)
open SchwingerApprox (Sums Local)
open SchwingerFunctions (value)
open SchwingerShift (pull move source push)
open SchwingerSpace (space test Index insertTest total flow)
open SchwingerPositive (norm_flip)
open PlaneReflection (θ)
open BulkDistribution (Plane)
open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem products {F : Points k → ℝ} {G : Points l → ℝ} (h : Sums Local F) (g : Sums Local G) :
    Sums Local (pair F G θ 0) := by
  induction h with
  | add _ _ a b => rw [SchwingerBlocks.add_first]; exact a.add b
  | scale r _ a => rw [SchwingerBlocks.scale_first]; exact a.scale r
  | pure f a =>
    induction g with
    | add _ _ b c => rw [SchwingerBlocks.add_second]; exact b.add c
    | scale r _ b => rw [SchwingerBlocks.scale_second]; exact b.scale r
    | pure g b =>
      rw [SchwingerBlocks.tensor_pair]
      apply Sums.pure
      intro i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact ⟨(a i).1.comp θ.contDiff,(a i).2.comp_homeomorph θ.toHomeomorph⟩
      | right j =>
        simp only [Fin.append_right,sub_zero]
        exact b j

theorem fit_both (P : Joint k) (a : Plane) :
    ∃ f, Fits P f ∧ Fits (move a P) (fun m => pull a (f m)) ∧ ∀ m, Sums Local (f m) := by
  obtain ⟨f,h,b⟩ := SchwingerBlocks.choose P
  let C := ((1+‖a‖)^4)^k
  have u : Tendsto (fun m => δ m * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using small.mul_const C
  have g (i) : ∃ m, i ≤ m ∧ δ m * C ≤ δ i := by
    obtain ⟨m,v,p⟩ := ((eventually_ge_atTop i).and (u.eventually_lt_const (dpos i))).exists
    exact ⟨m,v,p.le⟩
  choose j d e using g
  refine ⟨f ∘ j,fun i z => (h _ _).trans (mul_le_mul_of_nonneg_right
    (SchwingerVectors.smaller (d i)) (wpos _).le),fun i z => ?_,fun i => b _⟩
  refine (h (j i) (fun l => z l - a)).trans ?_
  refine (mul_le_mul_of_nonneg_left (SchwingerShift.weight a z) (dpos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e _) (wpos _).le

def frame (d : ℕ) (r : ℝ) : SchwingerFunctions.Frame d :=
  ⟨PatchLimit.identity,(0,r),Equiv.refl _⟩

theorem common (r : ℝ) (F : Points k → ℝ) (G : Points l → ℝ) :
    pair F G θ 0 ∘ SchwingerFunctions.move (frame (k+l) r) =
      pair (pull (0,r) F) (pull (0,r) G) θ 0 := by
  have e (z : Plane) : θ (z-(0,r)) = θ z - (0,r) := by
    change (-(z.1-0),z.2-r) = (-z.1-0,z.2-r)
    rw [sub_zero,sub_zero]
  funext x
  change pair F G θ 0 (fun i => x i - (0,r)) = _
  simp only [pair,e,sub_zero,pull]

include ht hs in
theorem invariant (r : ℝ) (P : Joint k) (Q : Joint l) :
    value t (pair (move (0,r) P) (move (0,r) Q) θ 0) = value t (pair P Q θ 0) := by
  obtain ⟨f,u,v,a⟩ := fit_both P (0,r)
  obtain ⟨g,w,z,b⟩ := fit_both Q (0,r)
  choose c h using fun i => SchwingerFunctions.simple ht hs (products (a i) (b i))
  have d (i) := h i (SchwingerFunctions.origin (k+l))
  simp_rw [SchwingerFunctions.at_origin] at d
  have e (i) := h i (frame (k+l) r)
  unfold SchwingerFunctions.apply at e
  simp only [common] at e
  exact tendsto_nhds_unique (SchwingerBlocks.paired ht v z norm_flip 0 e).2
    (SchwingerBlocks.paired ht u w norm_flip 0 d).2

section Totality
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem continuous_from_total {a : J → E} (d : CyclicIsometry.Total a)
    (V : ℝ → E ≃ₗᵢ[ℂ] E) (c : ∀ i, Continuous (fun r => V r (a i))) (x : E) :
    Continuous (fun r => V r x) := by
  let S : Submodule ℂ E :=
    { carrier := {y | Continuous (fun r => V r y)}
      zero_mem' := by simp; exact continuous_const
      add_mem' := by
        intro y z h g
        change Continuous (fun r => V r y) at h
        change Continuous (fun r => V r z) at g
        change Continuous (fun r => V r (y + z))
        simp only [map_add]
        exact h.add g
      smul_mem' := by
        intro b y h
        change Continuous (fun r => V r y) at h
        change Continuous (fun r => V r (b • y))
        simp only [map_smul]
        exact (continuous_const (y := b)).smul h }
  have h : IsClosed (S : Set E) := by
    apply IsSeqClosed.isClosed
    intro u y hu hy
    have p : TendstoUniformly (fun n r => V r (u n)) (fun r => V r y) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε e
      filter_upwards [Metric.tendsto_nhds.mp hy ε e] with n hn r
      rw [(V r).isometry.dist_eq,dist_comm]
      exact hn
    exact p.continuous (Eventually.of_forall hu).frequently
  change x ∈ S
  rw [CyclicIsometry.full d h c]
  exact Submodule.mem_top

theorem agree {a : J → E} (d : CyclicIsometry.Total a) (F G : E →L[ℂ] E)
    (h : ∀ i, F (a i) = G (a i)) (x : E) : F x = G x := by
  have p := CyclicIsometry.full d (S := LinearMap.eqLocus F.toLinearMap G.toLinearMap)
    (isClosed_eq F.continuous G.continuous) h
  exact show x ∈ LinearMap.eqLocus F.toLinearMap G.toLinearMap from
    p.symm ▸ Submodule.mem_top
end Totality

def spatial (r : ℝ) (P : source k) := push (0,r) le_rfl P

theorem spatial_zero (P : source k) : spatial 0 P = P := by
  apply Subtype.ext
  ext x
  exact congrArg P.val (sub_zero x)

theorem spatial_add (r s : ℝ) (P : source k) :
    spatial (r+s) P = spatial r (spatial s P) := by
  apply Subtype.ext
  ext x
  change P.val (x - fun _ => (0,r+s)) = P.val (x - (fun _ => (0,r)) - (fun _ => (0,s)))
  rw [sub_sub]
  congr 1
  funext i
  simp

theorem spatial_cont (P : source k) : Continuous (fun r => spatial r P) := by
  apply Continuous.subtype_mk
  exact (SchwartzMoves.orbit P.val).comp (show Continuous
    (fun r : ℝ => fun _ : Fin k => ((0,r) : Plane)) by fun_prop)

section Representation
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (a : J → E) (d : CyclicIsometry.Total a) (b : ℝ → J → J)
  (z : ∀ i, b 0 i = i) (g : ∀ r s i, b (r+s) i = b r (b s i))
  (p : ∀ r i j, ⟪a i,a j⟫_ℂ = ⟪a (b r i),a (b r j)⟫_ℂ)
  (c : ∀ i, Continuous (fun r => a (b r i)))

include d z g p in
theorem extend (r : ℝ) : ∃ V : E ≃ₗᵢ[ℂ] E, ∀ i, V (a i) = a (b r i) := by
  obtain ⟨V,h⟩ := CyclicIsometry.extension a (fun i => a (b r i)) d (p r)
  have onto : Function.Surjective V := by
    suffices LinearMap.range V.toLinearMap = ⊤ from LinearMap.range_eq_top.mp this
    refine CyclicIsometry.full d V.isometry.isClosedEmbedding.isClosed_range fun i => ?_
    refine ⟨a (b (-r) i),?_⟩
    exact (h _).trans (congrArg a ((g r (-r) i).symm.trans (by rw [add_neg_cancel,z])))
  exact ⟨LinearIsometryEquiv.ofSurjective V onto,h⟩

include d z g p c in
theorem represent : ∃ V : Stone.Flow E, ∀ r i, V.U r (a i) = a (b r i) := by
  choose V h using extend a d b z g p
  have a₀ (x : E) : V 0 x = x := by
    refine CyclicIsometry.determine d (A := (V 0).toLinearIsometry)
      (B := LinearIsometry.id) (fun i => ?_) x
    exact (h 0 i).trans (congrArg a (z i))
  have plus (r s : ℝ) (x : E) : V (r+s) x = V r (V s x) := by
    refine CyclicIsometry.determine d (A := (V (r+s)).toLinearIsometry)
      (B := (V r).toLinearIsometry.comp (V s).toLinearIsometry) (fun i => ?_) x
    change V (r+s) (a i) = V r (V s (a i))
    rw [h,h,h,g]
  have cont := continuous_from_total d V (by
    intro i
    simp_rw [h]
    exact c i)
  exact ⟨⟨V,a₀,plus,cont⟩,h⟩

end Representation

def changeSpace (r : ℝ) (i : Index) : Index := ⟨i.1,spatial r i.2⟩

theorem unitary : ∃ V : Stone.Flow (space ht hs),
    ∀ r i, V.U r (test ht hs i) = test ht hs (changeSpace r i) := by
  refine represent (test ht hs) (total ht hs) changeSpace ?_ ?_ ?_ ?_
  · rintro ⟨k,P⟩
    exact congrArg (Sigma.mk k) (spatial_zero P)
  · rintro r s ⟨k,P⟩
    exact congrArg (Sigma.mk k) (spatial_add r s P)
  · intro r i j
    exact (SchwingerSpace.gram ht hs i.2 j.2).trans
      ((congrArg Complex.ofReal (invariant ht hs r i.2.val j.2.val).symm).trans
        (SchwingerSpace.gram ht hs (spatial r i.2) (spatial r j.2)).symm)
  · intro i
    exact (insertTest ht hs i.1).continuous.comp (spatial_cont i.2)

open SchwingerSpace (Ω)

def momentumFlow := (unitary ht hs).choose

theorem on_test (r : ℝ) (P : source k) :
    (momentumFlow ht hs).U r (insertTest ht hs k P) = insertTest ht hs k (spatial r P) :=
  (unitary ht hs).choose_spec r ⟨k,P⟩

theorem fixes (r : ℝ) : (momentumFlow ht hs).U r (Ω ht hs) = Ω ht hs := by
  have e : spatial r SchwingerSpace.unit = SchwingerSpace.unit := by
    apply Subtype.ext
    ext x
    exact congrArg SchwingerSpace.unit.val (Subsingleton.elim _ _)
  exact (on_test ht hs r SchwingerSpace.unit).trans (congrArg (insertTest ht hs 0) e)

theorem perpendicular (P : source k) (r s : ℝ) (p : 0 ≤ s) :
    spatial r (push (s,0) p P) = push (s,0) p (spatial r P) := by
  apply Subtype.ext
  ext x
  change P.val (x - (fun _ => (0,r)) - (fun _ => (s,0))) =
    P.val (x - (fun _ => (s,0)) - (fun _ => (0,r)))
  rw [sub_right_comm]

theorem heat_commutes (r : ℝ) {s : ℝ} (p : 0 ≤ s) (x : space ht hs) :
    (flow ht hs).T s ((momentumFlow ht hs).U r x) =
      (momentumFlow ht hs).U r ((flow ht hs).T s x) := by
  let B := ((momentumFlow ht hs).U r).toLinearIsometry.toContinuousLinearMap
  refine agree (total ht hs) (((flow ht hs).T s).comp B) (B.comp ((flow ht hs).T s)) ?_ x
  rintro ⟨k,P⟩
  change (flow ht hs).T s ((momentumFlow ht hs).U r (insertTest ht hs k P)) =
    (momentumFlow ht hs).U r ((flow ht hs).T s (insertTest ht hs k P))
  exact (congrArg ((flow ht hs).T s) (on_test ht hs r P)).trans
    ((SchwingerSpace.shift ht hs (spatial r P) p).trans
      ((congrArg (insertTest ht hs k) (perpendicular P r s p).symm).trans
        (((on_test ht hs r _).symm).trans (congrArg ((momentumFlow ht hs).U r)
          (SchwingerSpace.shift ht hs P p).symm))))

open SchwingerClock (time)


section Groups
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem continue_commutation (F : HeatGenerator.Flow E) (T V : Stone.Flow E)
    (gen : Stone.generator T = HeatGenerator.H F)
    (norm : ∀ s, 0 ≤ s → ∀ x, ‖F.T s x‖ ≤ ‖x‖)
    (eq : ∀ r s, 0 ≤ s → ∀ x, F.T s (V.U r x) = V.U r (F.T s x))
    (r u : ℝ) (x : E) : T.U u (V.U r x) = V.U r (T.U u x) := by
  apply ext_inner_left ℂ
  intro y
  have e (s : ℝ) (p : 0 < s) :
      HeatBoundary.value F T y (V.U r x) (-(s:ℂ)*Complex.I) =
        HeatBoundary.value F T (V.U (-r) y) x (-(s:ℂ)*Complex.I) := by
    rw [HeatBoundary.imaginary,HeatBoundary.imaginary,eq r s p.le,Stone.move]
  have z := SchwingerClock.boundary_eq (HeatBoundary.holomorphic F T gen norm y (V.U r x))
    (HeatBoundary.holomorphic F T gen norm (V.U (-r) y) x) (HeatBoundary.continuous _ _ _ _)
    (HeatBoundary.continuous _ _ _ _) e u
  rw [HeatBoundary.time,HeatBoundary.time,← Stone.move V y _ r] at z
  exact z

omit [CompleteSpace E] in
theorem continuous_pair (T V : Stone.Flow E) (x : E) :
    Continuous (fun a : Plane => T.U a.1 (V.U a.2 x)) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have h := ((V.strong x).comp
    (continuous_snd (X := ℝ) (Y := ℝ))).tendsto a
  have e := ((T.strong (V.U a.2 x)).comp
    (continuous_fst (X := ℝ) (Y := ℝ))).tendsto a
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos p),
    Metric.tendsto_nhds.mp e _ (half_pos p)] with b u v
  refine (dist_triangle _ (T.U b.1 (V.U a.2 x)) _).trans_lt ?_
  rw [(T.U b.1).isometry.dist_eq]
  exact (add_lt_add u v).trans_eq (add_halves ε)

end Groups

theorem commutes (r u : ℝ) (x : space ht hs) :
    (time ht hs).U u ((momentumFlow ht hs).U r x) =
      (momentumFlow ht hs).U r ((time ht hs).U u x) := by
  exact continue_commutation (flow ht hs) (time ht hs) (momentumFlow ht hs)
    (SchwingerClock.generator ht hs) (SchwingerSpace.contraction ht hs)
    (fun r _ p => heat_commutes ht hs r p) r u x

/-- The two translation parameters are Minkowski time and space. -/
def translate (a : Plane) := ((momentumFlow ht hs).U a.2).trans ((time ht hs).U a.1)

theorem zero (x : space ht hs) : translate ht hs 0 x = x := by
  change (time ht hs).U 0 ((momentumFlow ht hs).U 0 x) = x
  rw [(momentumFlow ht hs).zero,(time ht hs).zero]

theorem add (a b : Plane) (x : space ht hs) :
    translate ht hs (a+b) x = translate ht hs a (translate ht hs b x) := by
  let T := time ht hs
  let V := momentumFlow ht hs
  change T.U (a.1+b.1) (V.U (a.2+b.2) x) =
    T.U a.1 (V.U a.2 (T.U b.1 (V.U b.2 x)))
  exact (T.add a.1 b.1 _).trans (congrArg (T.U a.1)
    ((congrArg (T.U b.1) (V.add a.2 b.2 x)).trans (commutes ht hs a.2 b.1 _)))

theorem vacuum (a : Plane) : translate ht hs a (Ω ht hs) = Ω ht hs := by
  exact (congrArg ((time ht hs).U a.1) (fixes ht hs a.2)).trans (SchwingerClock.fixed ht hs a.1)

theorem strong (x : space ht hs) : Continuous (fun a => translate ht hs a x) := by
  exact continuous_pair (time ht hs) (momentumFlow ht hs) x

theorem displaced (P : source k) (Q : source l) (s r : ℝ) :
    pair P.val (spatial r Q).val θ (s,0) = pair P.val Q.val θ (s,r) := by
  funext x
  unfold pair
  congr 1
  change Q.val (fun j => x (Fin.natAdd k j) - (s,0) - (0,r)) = _
  congr 1
  funext j
  simp [sub_sub]

set_option maxHeartbeats 700000 in
theorem continuation (P : source k) (Q : source l) (r : ℝ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f HeatBoundary.lower ∧ Continuous f ∧
      (∀ z ∈ HeatBoundary.lower, ‖f z‖ ≤ ‖insertTest ht hs k P‖ * ‖insertTest ht hs l Q‖) ∧
      (∀ s : ℝ, 0 ≤ s → f (-(s:ℂ)*Complex.I) = (value t (pair P.val Q.val θ (s,r)) : ℂ)) ∧
      ∀ u : ℝ, f u = ⟪insertTest ht hs k P,translate ht hs (u,r) (insertTest ht hs l Q)⟫_ℂ := by
  obtain ⟨f,d,c,b,h,w⟩ := SchwingerClock.continuation ht hs P (spatial r Q)
  refine ⟨f,d,c,fun z p => (b z p).trans_eq ?_,fun s p => (h s p).trans ?_,fun u => (w u).trans ?_⟩
  · exact congrArg (‖insertTest ht hs k P‖ * ·)
      ((congrArg norm (on_test ht hs r Q).symm).trans
        (((momentumFlow ht hs).U r).norm_map _))
  · exact congrArg (fun F => (value t F : ℂ)) (displaced P Q s r)
  · exact congrArg (inner ℂ (insertTest ht hs k P))
      (congrArg ((time ht hs).U u) (on_test ht hs r Q).symm)

end
end FromAxioms.SchwingerSpatial
