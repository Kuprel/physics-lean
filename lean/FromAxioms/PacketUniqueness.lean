import FromAxioms.ThreePacketBoundary

/-!
# The two-time scalar boundary is fixed by the Euclidean moments

Analytic uniqueness in each gap fixes the function throughout the tube.
Testing then transfers every finite linear identity of Euclidean moments
to the corresponding real-time distributions. No choice of Hilbert
completion, clipping procedure or continuation enters the specification.
-/
namespace FromAxioms.PacketUniqueness
open TubeEdge HeatInsertions HeatBoundary SchwartzEdge
open TwoTimeLimit (euclidean)
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def axis (s : ℝ) := -(s:ℂ)*I

theorem below {s : ℝ} (p : 0 < s) : axis s ∈ lower := by
  change (axis s).im < 0
  simpa [axis] using p

theorem identity {f g : ℂ → ℂ} (a : DifferentiableOn ℂ f lower)
    (b : DifferentiableOn ℂ g lower) (h : ∀ s : ℝ, 0 < s → f (axis s) = g (axis s)) :
    EqOn f g lower := by
  have u : IsOpen lower := isOpen_lt continuous_im continuous_const
  have v : IsPreconnected lower := (convex_halfSpace_lt imLm.isLinear 0).isPreconnected
  refine (a.analyticOnNhd u).eqOn_of_preconnected_of_mem_closure (b.analyticOnNhd u) v
    (below zero_lt_one) ?_
  have k : Continuous axis := by unfold axis; fun_prop
  apply mem_closure_of_tendsto ((k.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 1 < t := ht
  refine ⟨h t (zero_lt_one.trans p),?_⟩
  intro e
  have r := congrArg im (show axis t = axis 1 from e)
  simp [axis] at r
  exact p.ne r.symm

theorem tube_identity {W V : Pair → ℂ} (a : DifferentiableOn ℂ W tube)
    (b : DifferentiableOn ℂ V tube)
    (h : ∀ s r : ℝ, 0 < s → 0 < r → W (euclidean s r) = V (euclidean s r)) :
    EqOn W V tube := by
  have k (r : ℝ) (p : 0 < r) : EqOn (fun z => W (z,axis r)) (fun z => V (z,axis r)) lower :=
    identity (a.comp (f := fun z => (z,axis r)) (by fun_prop) (fun _ u => ⟨u,below p⟩))
      (b.comp (f := fun z => (z,axis r)) (by fun_prop) (fun _ u => ⟨u,below p⟩))
      (fun s q => h s r q p)
  rintro ⟨z,w⟩ ⟨u,v⟩
  exact identity (a.comp (f := fun t => (z,t)) (by fun_prop) (fun _ m => ⟨u,m⟩))
    (b.comp (f := fun t => (z,t)) (by fun_prop) (fun _ m => ⟨u,m⟩)) (fun r hr => k r hr u) v

abbrev Moments := ℝ → ℝ → ℂ
abbrev Distribution := Test →L[ℂ] ℂ

def Represents (M : Moments) (L : Distribution) : Prop :=
  ∃ W : Pair → ℂ, DifferentiableOn ℂ W tube ∧
    (∀ s r : ℝ, 0 < s → 0 < r → W (euclidean s r) = M s r) ∧
    (∀ (p : Test) (y : ℝ), 0 < y → y ≤ 1 → Integrable (fun x => p x * slice W y x)) ∧
    ∀ p : Test, Tendsto (pairing (slice W) p) (𝓝[>] 0) (𝓝 (L p))

variable {M N : Moments} {L R : Distribution}

theorem unique (a : Represents M L) (b : Represents N R)
    (h : ∀ s r : ℝ, 0 < s → 0 < r → M s r = N s r) : L = R := by
  obtain ⟨W,f,u,_,l⟩ := a
  obtain ⟨V,g,v,_,k⟩ := b
  have j := tube_identity f g (fun s r p q =>
    (u s r p q).trans ((h s r p q).trans (v s r p q).symm))
  apply ContinuousLinearMap.ext
  intro p
  refine tendsto_nhds_unique ((l p).congr' ?_) (k p)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have w (x : Times) : W (point y x) = V (point y x) := j (TubeEdge.mem hy x)
  simp only [pairing,slice,w]

theorem zero : Represents 0 0 := by
  refine ⟨fun _ => 0,differentiableOn_const _,by simp,by simp [slice],fun p => ?_⟩
  unfold pairing slice
  simp

theorem add (a : Represents M L) (b : Represents N R) : Represents (M+N) (L+R) := by
  obtain ⟨W,f,u,i,l⟩ := a
  obtain ⟨V,g,v,j,k⟩ := b
  refine ⟨fun z => W z+V z,f.add g,fun s r p q => congrArg₂ (·+·) (u s r p q) (v s r p q),
    fun p y hy q => ?_,fun p => ?_⟩
  · simp only [slice,mul_add]
    exact (i p y hy q).add (j p y hy q)
  · refine ((l p).add (k p)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with y hy
    simp only [pairing,slice,mul_add]
    exact (integral_add (i p y hy.1 hy.2) (j p y hy.1 hy.2)).symm

theorem scale (c : ℂ) (a : Represents M L) : Represents (c • M) (c • L) := by
  obtain ⟨W,f,u,i,l⟩ := a
  refine ⟨fun z => c*W z,f.const_mul c,fun s r p q => congrArg (c*·) (u s r p q),
    fun p y hy q => ?_,fun p => ?_⟩
  · simp only [slice,mul_left_comm (p _) c]
    exact (i p y hy q).const_mul c
  · refine ((l p).const_smul c).congr (fun y => ?_)
    simp only [pairing,slice,mul_left_comm (p _) c,integral_const_mul,smul_eq_mul]

/-- Finite relations can be proved entirely at positive Euclidean gaps. -/
theorem relation {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (m : ι → Moments) (l : ι → Distribution) (a : ∀ i, Represents (m i) (l i))
    (b : Represents N R)
    (e : ∀ x y : ℝ, 0 < x → 0 < y → ∑ i ∈ s, c i * m i x y = N x y) :
    ∑ i ∈ s, c i • l i = R := by
  have k (t : Finset ι) : Represents (∑ i ∈ t, c i • m i) (∑ i ∈ t, c i • l i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | @insert i t h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact add (scale _ (a i)) ih
  exact unique (k s) b (fun x y p q => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e x y p q)

open ThreePackets
open FieldProducts (Packet)
open SmearFourth (Weak)
variable {t d : ℝ} (ht : Weak t) (u m v : Packet)

def data (d : ℝ) : Moments := fun s r => (moment ht u m v d s r : ℂ)

theorem realize (A : ScalarTransfer.Model ht) (b : 0 < d) (h : Fits m d) :
    ∃ L : Distribution, Represents (data ht u m v d) L ∧
      ∀ p : Test, Tendsto (pairing (slice (ScalarTube.continuation A u m v b h)) p)
        (𝓝[>] 0) (𝓝 (L p)) := by
  obtain ⟨a,e,g⟩ := ScalarTube.reconstruction A u m v b h
  obtain ⟨L,j⟩ := ThreePacketBoundary.boundary A u m v b h
  have k (p : Test) : Tendsto (pairing (slice (ScalarTube.continuation A u m v b h)) p)
      (𝓝[>] 0) (𝓝 (L p)) := by
    unfold pairing slice
    simp_rw [coords]
    exact j p
  exact ⟨L,⟨_,a,e,fun p _ => SchwartzEdge.integrable (family a g) p,k⟩,k⟩

theorem canonical (b : 0 < d) (h : Fits m d) :
    ∃! L : Distribution, Represents (data ht u m v d) L := by
  obtain ⟨L,a,_⟩ := realize ht u m v (ScalarTransfer.build ht) b h
  exact ⟨L,a,fun _ j => unique j a (fun _ _ _ _ => rfl)⟩

end
end FromAxioms.PacketUniqueness
