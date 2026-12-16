import FromAxioms.RecordSignals

/-!
# Fixing the scale of record charts by a shared length comparison

A simultaneous pair supplies a spatial distance to a binary detector.
Only simultaneous pairs in the actual charts are calibrated. A nonzero
transverse pair determines the dilation of one chart change. Its squared
interval law then extends to the generated group, even for compositions
whose intermediate readings are not simultaneous.
-/
namespace FromAxioms
noncomputable section
open RecordSignals SourceNode Causality CausalCone CausalFrames SignalAccess
  RodCalibration Module Set
open scoped InnerProductSpace

variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rod protocol uses a common injective scale on simultaneous pairs.
The general probability comparison is the separate A19 predicate. -/
structure SourceNode.A19.rod (D : Experiment F X E) (r : F → X × X → Unit → ℝ) : Prop where
  valid : ∀ i z, r i z () ∈ Icc (0:ℝ) 1
  scale : ∃ meter : ℝ → ℝ, Function.Injective meter ∧
    ∀ i x y, (D.chart i y - D.chart i x).2 = 0 →
      r i (x,y) () = meter ‖(D.chart i y - D.chart i x).1‖

namespace FrameReadings

omit [InnerProductSpace ℝ E] in
theorem distances {D : Experiment F X E} {r : F → X × X → Unit → ℝ}
    (compare : A19 r) (rod : A19.rod D r) (i j : F) (x y : X)
    (hi : (D.chart i y - D.chart i x).2 = 0)
    (hj : (D.chart j y - D.chart j x).2 = 0) :
    ‖(D.chart j y - D.chart j x).1‖ = ‖(D.chart i y - D.chart i x).1‖ := by
  obtain ⟨meter,inj,cal⟩ := rod.scale
  apply inj
  rw [← cal _ _ _ hj,← cal _ _ _ hi]
  exact compare j i _ _

variable {D : Experiment F X E}
  (same : A19 D.prob) (records : A19.records D)
  (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D)
  {r : F → X × X → Unit → ℝ} (compare : A19 r) (rod : A19.rod D r)

/-- Use the measured labels, with bijectivity proved by the signal experiment. -/
def charts (i : F) : X ≃ E × ℝ :=
  Equiv.ofBijective (D.chart i) ((signal_access records a20 a21 trials).2.2.1 i)

local notation "obs" => charts records a20 a21 trials
local notation "groupOf" => changes obs

include same in
theorem protocol :
    Causal D.limit groupOf ∧ Signals D.limit groupOf (Flash D.limit) := by
  obtain ⟨e,labels,causal,_⟩ := inertial_frame_action D same records a20 a21 trials
  obtain ⟨u,read,_,_,_,signals⟩ := signal_relay D same records a20 a21 trials
  have he : e = obs := funext fun i => Equiv.ext (labels i)
  have hu : u = obs := funext fun i => Equiv.ext (read i)
  exact ⟨he ▸ causal,hu ▸ signals⟩

variable (dim : 2 ≤ finrank ℝ E)

include dim in
/-- For a single chart change choose a pair simultaneous in both systems.
The scale is fixed before using any inverse or composition of rod tests. -/
theorem single {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}
    (order : Causal c G) {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G)
    (agree : ∀ p q, (q-p).2 = 0 → (g q-g p).2 = 0 → ‖(g q-g p).1‖ = ‖(q-p).1‖)
    (p q : E × ℝ) :
    minkC c (g q-g p) (g q-g p) = minkC c (q-p) (q-p) := by
  have hc := order.speed.ne'
  have auto := causalAuto_rescale (g := g) hc (order.influence g hg)
    (order.influence g⁻¹ (G.inv_mem hg))
  obtain ⟨lam,hl,L,hL,ht,aff⟩ := CausalLorentz.zeeman dim auto
  obtain ⟨x,hx,zero⟩ := transverse dim L
  have scaled : stretch c (g (x,0) - g 0) = Real.sqrt lam • L (x,0) := by
    have e := aff (x,0)
    rw [rescale_apply,rescale_apply,map_zero,stretch_apply c⁻¹,mul_zero] at e
    rw [map_sub,e,add_sub_cancel_left]
  have sim : (g (x,0) - g 0).2 = 0 := by
    have e := congrArg Prod.snd scaled
    rw [stretch_apply,Prod.smul_snd,zero,smul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  have len : ‖(g (x,0) - g 0).1‖ = ‖x‖ := by
    simpa using agree 0 (x,0) (by simp) sim
  have nl : ‖(L (x,0)).1‖ = ‖x‖ := by
    have eq := hL (x,0) (x,0)
    rw [mink_self,mink_self,zero] at eq
    simpa using eq
  have vec : (g (x,0) - g 0).1 = Real.sqrt lam • (L (x,0)).1 := congrArg Prod.fst scaled
  rw [vec,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),nl] at len
  have unit := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (len.trans (one_mul _).symm)
  simp only [unit,one_smul] at aff
  obtain ⟨A,iso,_,formula⟩ := poincare_of_rescale hc hL ht aff
  rw [formula q,formula p,add_sub_add_left_eq_sub,← map_sub,iso]

include same compare rod dim

/-- Preservation of squared intervals is closed under all finite products.
Intermediate charts need not keep the tested pair simultaneous. -/
theorem intervals (g : Equiv.Perm (E × ℝ)) (hg : g ∈ groupOf) (p q : E × ℝ) :
    minkC D.limit (g q-g p) (g q-g p) = minkC D.limit (q-p) (q-p) := by
  let Q (x y : E × ℝ) := minkC D.limit (y-x) (y-x)
  have eq (i j : F) (x y : X) : Q (obs j x) (obs j y) = Q (obs i x) (obs i y) := by
    let f := (obs i).symm.trans (obs j)
    have move (z : X) : f (obs i z) = obs j z := by simp [f]
    have agree (a b : E × ℝ) (ha : (b-a).2 = 0) (hb : (f b-f a).2 = 0) :
        ‖(f b-f a).1‖ = ‖(b-a).1‖ := by
      obtain ⟨u,rfl⟩ := (obs i).surjective a
      obtain ⟨v,rfl⟩ := (obs i).surjective b
      rw [move,move] at hb ⊢
      exact distances compare rod i j u v ha hb
    have e := single dim (protocol same records a20 a21 trials).1
      (change_mem obs i j) agree (obs i x) (obs i y)
    change Q (f (obs i x)) (f (obs i y)) = _ at e
    rwa [move,move] at e
  have rel (i j : F) (x y : X) :
      Q (obs i x) (obs i y) = Q p q ↔ Q (obs j x) (obs j y) = Q p q := by
    rw [eq i j x y]
  exact (generated obs (R := fun u v => Q u v = Q p q) rel g hg p q).mp rfl

/-- The shared rod test now holds on the entire generated group. -/
theorem rods : Rods groupOf := by
  intro g hg p q sim sim'
  have h := intervals same records a20 a21 trials compare rod dim g hg p q
  rw [minkC_self,minkC_self,sim,sim'] at h
  nlinarith [norm_nonneg (q-p).1]

theorem rod_calibration :
    Signals D.limit groupOf (Flash D.limit) ∧ Rods groupOf ∧
      ∀ g ∈ groupOf, rate g = rate ⇑g⁻¹ := by
  have hs := (protocol same records a20 a21 trials).2
  have hr := rods same records a20 a21 trials compare rod dim
  exact ⟨hs,hr,(RodCalibration.relativity dim hs hr).reciprocity⟩

theorem affine_frames [FiniteDimensional ℝ E] (g : Equiv.Perm (E × ℝ)) (hg : g ∈ groupOf) :
    ∃ L : (E × ℝ) →L[ℝ] (E × ℝ),
      (∀ v w, minkC D.limit (L v) (L w) = minkC D.limit v w) ∧
      0 < (L ((0:E),(1:ℝ))).2 ∧ ∀ p, g p = g 0 + L p :=
  calibrated dim (protocol same records a20 a21 trials).1
    (rod_calibration same records a20 a21 trials compare rod dim).2.2 hg

/-- Scaling all coordinates by two preserves every signal comparison.
This particular map cannot occur in the calibrated group. -/
theorem excluded_dilation :
    ∃ f : Equiv.Perm (E × ℝ), (∀ p, f p = (2:ℝ) • p) ∧
      (∀ p q, BeforeC D.limit p q ↔ BeforeC D.limit (f p) (f q)) ∧
      rate f = 2 ∧ rate f.symm = 1/2 ∧ f ∉ groupOf := by
  obtain ⟨f,scale,_,forward,back,_,_⟩ := CausalLorentz.dilation_not_reciprocal (E := E)
  refine ⟨f,scale,?_,forward,back,?_⟩
  · intro p q
    rw [BeforeC,BeforeC,scale p,scale q,← smul_sub,Prod.smul_fst,Prod.smul_snd,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),smul_eq_mul,mul_left_comm]
    exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).symm
  · intro hf
    have diff := (rod_calibration same records a20 a21 trials compare rod dim).2.2 f hf
    exact (by norm_num : (2:ℝ) ≠ 1/2) (forward.symm.trans (diff.trans back))

/-- Alignment is tested at the origin, two axis events and the transverse
plane. It does not prescribe linearity or any time readings. -/
def Aligned (e : E) (g : Equiv.Perm (E × ℝ)) : Prop :=
  g 0 = 0 ∧ (∃ a : ℝ, 0 < a ∧ (g (e,0)).1 = a • e) ∧
    (∃ b : ℝ, (g (0,1)).1 = b • e) ∧
    ∀ y : E, ⟪e,y⟫_ℝ = 0 → g (y,0) = (y,0)

variable [FiniteDimensional ℝ E]

theorem aligned_boost {e : E} (unit : ‖e‖ = 1)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ groupOf) (aligned : Aligned e g) :
    ∃ v ∈ Ioo (-D.limit) D.limit,
      IsBoostAlong e g v (Relativity.gam D.limit v)
        (-(v / D.limit ^ 2) * Relativity.gam D.limit v) (Relativity.gam D.limit v) := by
  obtain ⟨base,⟨a,ha,axis⟩,⟨b,time⟩,orth⟩ := aligned
  obtain ⟨L,_,_,aff⟩ := affine_frames same records a20 a21 trials compare rod dim g hg
  simp only [base,zero_add] at aff
  let v := -b / a
  have boost : IsBoostAlong e g v a (g (e,0)).2 (g (0,1)).2 := by
    refine ⟨ha,fun s t y hy => ?_⟩
    have sum : (s • e + y,t) = s • ((e,0) : E × ℝ) + t • ((0,1) : E × ℝ) + (y,0) := by
      simp
    rw [sum,aff,map_add,map_add,map_smul,map_smul,← aff,← aff,← aff,orth y hy]
    ext
    · simp only [Prod.fst_add,Prod.smul_fst,axis,time,smul_smul,← add_smul]
      have co : s*a + t*b = a*(s-v*t) := by unfold v; field_simp; ring
      rw [co]
    · simp [mul_comm]
  obtain ⟨inside,x,y,z⟩ := boost_along_eq dim
    (protocol same records a20 a21 trials).1 unit hg boost
  refine ⟨v,inside,?_⟩
  rw [← x,← y]
  exact z ▸ boost

/-- The measured maximum is preserved on light trips and strictly exceeds
the magnitude of the relative velocity of any aligned pair of frames. -/
theorem invariant_speed :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
    (∀ g ∈ groupOf, ∀ p q, Flash D.limit p q ↔ Flash D.limit (g p) (g q)) ∧
    ∀ e : E, ‖e‖ = 1 → ∀ g ∈ groupOf, Aligned e g →
      ∃ v : ℝ, |v| < D.limit ∧ (g (v • e,1)).1 = 0 := by
  have sig := (protocol same records a20 a21 trials).2
  refine ⟨sig.speed,(signal_access records a20 a21 trials).2.1,?_,?_⟩
  · intro g hg p q
    refine ⟨sig.agreement g hg p q,fun h => ?_⟩
    simpa using sig.agreement g⁻¹ ((groupOf).inv_mem hg) _ _ h
  intro e unit g hg aligned
  obtain ⟨v,hv,_,eq⟩ := aligned_boost same records a20 a21 trials compare rod dim unit hg aligned
  refine ⟨v,abs_lt.mpr hv,?_⟩
  simpa using congrArg Prod.fst (eq v 1 0 (by simp))

end FrameReadings
end
end FromAxioms
