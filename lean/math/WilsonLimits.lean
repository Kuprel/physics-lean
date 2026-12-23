import math.WilsonHalfSpace

/-!
# Infinite-volume Wilson states at every coupling

The Wilson laws on periodic lattices of even side have limits on ℤ^d at every real β,
because probability measures on a compact space form a compact space. The limit may
depend on the way the side is sent to infinity. Every limit is invariant under all
translations and under time reflection, and it is reflection positive. So every limit
has a transfer operator, at every coupling.

Whether that operator has a gap is a separate question. Uniqueness of the limit is
known here only for 0 ≤ β ≤ 1/1152.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
noncomputable section

/-! ## Translations of a torus -/

section
variable [Extra]
variable {L : ℕ} {G : Type}

/-- A translated configuration on the torus. -/
def slide (a : Site L) (x : Link L → G) : Link L → G := fun e => x (e.1 + a,e.2)

theorem shift_unroll (a : Axis → ℤ) (x : Link L → G) :
    shift a (unroll L x) = unroll L (slide (wrapSite L a) x) := by
  funext e
  refine congrArg x (Prod.ext (funext fun k => ?_) rfl)
  simp [wrap,wrapSite]

variable [NeZero L] {N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The Wilson law on a torus is translation invariant. -/
theorem slide_law (β : ℝ) (a : Site L) :
    MeasurePreserving (slide a) (law R ν L β) (law R ν L β) := by
  let E : Link L ≃ Link L := (Equiv.addRight a).prodCongr (Equiv.refl Axis)
  have c : Continuous (slide (G := G) a) := continuous_pi fun e => continuous_apply _
  have k := WilsonResampling.rearrange_haar ν E
  rw [WilsonMirror.law_eq]
  refine WilsonResampling.tilt_preserving _ _ ⟨slide a,c⟩ k fun x => ?_
  change Real.exp (-(∑ p, WilsonMirror.energy R β p (slide a x))) =
    Real.exp (-(∑ p, WilsonMirror.energy R β p x))
  rw [← ((Equiv.addRight a).prodCongr (Equiv.refl Plane)).sum_comp
    fun p => WilsonMirror.energy R β p x]
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun g : G => β * (1 - R.trace g)) ?_
  simp only [Sides.face,grid,slide,Equiv.prodCongr_apply,Equiv.coe_addRight,Equiv.coe_refl,
    Prod.map_fst,Prod.map_snd,id_eq,add_right_comm]

end

/-! ## Limits of the periodic lattices -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν]

/-- P is a limit of the Wilson laws on tori of even side 2n+2 as n → ∞, along some filter. -/
structure Limit (β : ℝ) (P : Measure (Cell → G)) : Prop where
  prob : IsProbabilityMeasure P
  tends : ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∀ f : C(Cell → G,ℝ),
    Tendsto (fun n : ℕ => ∫ x, f x ∂torus R ν β (2*n+1)) l (𝓝 (∫ x, f x ∂P))

/-- At every real β the periodic lattices have a limit. -/
theorem exists_limit (β : ℝ) : ∃ P, Limit R ν β P := by
  let q (n : ℕ) : ProbabilityMeasure (Cell → G) :=
    ⟨torus R ν β (2*n+1),torus_prob R ν (2*n+1)⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨P,_,hP⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map q) Filter.univ_mem
  refine ⟨P,⟨inferInstance,U,U.neBot,Ultrafilter.of_le atTop,fun f => ?_⟩⟩
  have v : Continuous fun Q : ProbabilityMeasure (Cell → G) => ∫ x, f x ∂(Q : Measure (Cell → G)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact f)
  exact (v.tendsto P).comp (show Tendsto q U (𝓝 P) from hP)

variable {R ν} [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- Every limit has the symmetries and the positivity needed for a transfer operator. -/
theorem Limit.translate (h : Limit R ν β P) (a : Axis → ℤ) : MeasurePreserving (shift a) P P := by
  have p := h.prob
  obtain ⟨l,_,_,t⟩ := h.tends
  refine preserve (shift_cont a) fun f => ?_
  refine tendsto_nhds_unique (t (f.comp (shiftMap a))) ((t f).congr fun n => ?_)
  have k := slide_law (L := 2*n+1+1) R ν β (wrapSite _ a)
  have i := integral_map (μ := law R ν (2*n+1+1) β) k.measurable.aemeasurable
    (f := fun x => f (unroll _ x)) (f.continuous.comp (unroll_cont _)).aestronglyMeasurable
  rw [k.map_eq] at i
  rw [torus_integral,torus_integral,i]
  simp only [← shift_unroll]
  rfl

theorem Limit.reflective (h : Limit R ν β P) : Reflective P := by
  have p := h.prob
  obtain ⟨l,nb,hl,t⟩ := h.tends
  refine ⟨p,fun n => h.translate _,preserve reflect_cont fun f => ?_,fun s F up hF => ?_⟩
  · refine tendsto_nhds_unique (t (f.comp ⟨reflect,reflect_cont⟩)) ((t f).congr fun n => ?_)
    have k := WilsonMirror.mirror_law (L := 2*n+1+1) R ν β
    have i := integral_map (μ := law R ν (2*n+1+1) β) k.measurable.aemeasurable
      (f := fun x => f (unroll _ x)) (f.continuous.comp (unroll_cont _)).aestronglyMeasurable
    rw [k.map_eq] at i
    rw [torus_integral,torus_integral,i]
    simp only [unroll_mirror]
    rfl
  refine ge_of_tendsto (t (F.comp ⟨reflect,reflect_cont⟩ * F)) ?_
  filter_upwards [(eventually_ge_atTop (s.sup size)).filter_mono hl] with k hk
  rw [torus_integral]
  have h := WilsonMirror.positive (L := 2*k+1+1) R ν (H := k+1) (by omega) (by omega) β
    (F.comp (unrollMap (2*k+1+1))) (fun x y q => hF _ _ fun e he => q _ ?_)
  · refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change F (unroll _ (WilsonMirror.mirror x)) * _ = _
    rw [unroll_mirror]
    rfl
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (up e he)
  have b : t ≤ k := by
    have a := (coord_le e 0).trans ((Finset.le_sup (f := size) he).trans hk)
    rwa [ht,Int.natAbs_natCast] at a
  have v : ((wrap (2*k+1+1) e).1 0).val = t := by
    change ((e.1 0 : ℤ) : ZMod (2*k+1+1)).val = t
    rw [ht,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
  unfold WilsonMirror.upper
  rw [v]
  split_ifs <;> omega

/-- **A transfer operator at every coupling.** -/
theorem transfer_exists (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) : ∃ P : Measure (Cell → G), Limit R ν β P ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (vec : Half G →ₗ[ℂ] H) (T : H →L[ℂ] H), Realizes P vec T := by
  obtain ⟨P,h⟩ := exists_limit R ν β
  exact ⟨P,h,h.reflective.realize⟩

/-! ## Agreement with the unique state at strong coupling -/

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

theorem state_limit (hb : 0 ≤ β) (hs : β ≤ 1/1152) : Limit R ν β (state R ν β) := by
  refine ⟨state_prob R ν hb hs,atTop,inferInstance,le_rfl,fun f => ?_⟩
  simp only [torus_integral]
  exact (state_tendsto R ν hb hs f).comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)

theorem Limit.unique (hb : 0 ≤ β) (hs : β ≤ 1/1152) (h : Limit R ν β P) : P = state R ν β := by
  have p := h.prob
  have q := state_prob R ν hb hs
  obtain ⟨l,_,hl,t⟩ := h.tends
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine tendsto_nhds_unique (t f.toContinuousMap) ?_
  simp only [torus_integral]
  exact ((state_tendsto R ν hb hs f.toContinuousMap).comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)).mono_left hl

end
end
end Theory.WilsonVacuum
