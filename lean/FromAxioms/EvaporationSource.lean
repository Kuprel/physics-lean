import FromAxioms.EvaporationWeyl
import FromAxioms.EvaporationProblem

/-!
# Testing the incoming state from scalar-field calibration

A concrete sufficient condition for the input test is calibration of
single Weyl pulses against a free cyclic scalar representation. It
suffices to check matrix elements between time translates of trials.
No identification of the incident sector with that free representation
is required in advance. The proof constructs one from the empty reading.
-/

namespace FromAxioms.EvaporationSource
open Filter CyclicIsometry EvaporationWeyl EvaporationCollapse EvaporationOrder
open EvaporationDynamics EvaporationInput EvaporationGeometry EvaporationReadout
open scoped Topology InnerProductSpace ComplexConjugate NNReal
noncomputable section

section Extension

variable {H X I α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] {Z : α → Type}
    [∀ z, NormedAddCommGroup (Z z)] [∀ z, InnerProductSpace ℂ (Z z)]

/-- The measured and comparison states can live in unrelated spaces.
Only the two isometries defining a sampled matrix entry need a common
codomain at each sample. -/
theorem extend {g : I → H} (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤)
    (L : Filter α) (P Q : ∀ z, H →ₗᵢ[ℂ] Z z) (V : H →ₗᵢ[ℂ] X) (A : X →L[ℂ] X)
    (h : ∀ i j, Tendsto (fun z => ⟪P z (g i),Q z (g j)⟫_ℂ) L (𝓝 ⟪V (g i),A (V (g j))⟫_ℂ))
    (ψ χ : H) : Tendsto (fun z => ⟪P z ψ,Q z χ⟫_ℂ) L (𝓝 ⟪V ψ,A (V χ)⟫_ℂ) := by
  let D := Submodule.span ℂ (Set.range g)
  let Limits (x y : H) := Tendsto (fun z => ⟪P z x,Q z y⟫_ℂ) L (𝓝 ⟪V x,A (V y)⟫_ℂ)
  have hs (x : H) (hx : x ∈ D) : ∀ y ∈ D, Limits x y := by
    change x ∈ Submodule.span ℂ (Set.range g) at hx
    unfold Limits
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      intro y hy
      change y ∈ Submodule.span ℂ (Set.range g) at hy
      induction hy using Submodule.span_induction with
      | mem _ hj => obtain ⟨j,rfl⟩ := hj; exact h i j
      | zero => simp only [map_zero,inner_zero_right]; exact tendsto_const_nhds
      | add _ _ _ _ a b => simpa only [map_add,inner_add_right] using a.add b
      | smul c _ _ ha => simpa only [map_smul,inner_smul_right] using ha.const_mul c
    | zero =>
      intro y _
      simp only [map_zero,inner_zero_left]
      exact tendsto_const_nhds
    | add _ _ _ _ a b =>
      intro y hy
      simpa only [map_add,inner_add_left] using (a y hy).add (b y hy)
    | smul c _ _ ha =>
      intro y hy
      simpa only [map_smul,inner_smul_left] using (ha y hy).const_mul (conj c)
  have hD : Dense (D : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr hd
  have hx (x : H) (hx : x ∈ D) : Limits x χ := by
    have he := LipschitzWith.uniformEquicontinuous
      (fun z y => ⟪P z x,Q z y⟫_ℂ) ‖x‖₊ (fun z => by
        rw [lipschitzWith_iff_dist_le_mul]
        intro y y'
        rw [dist_eq_norm,← inner_sub_right,← map_sub,dist_eq_norm]
        simpa only [LinearIsometry.norm_map,coe_nnnorm] using
          norm_inner_le_norm (𝕜 := ℂ) (P z x) (Q z (y - y')))
    have hc : Continuous (fun y => ⟪V x,A (V y)⟫_ℂ) :=
      continuous_const.inner (A.continuous.comp V.continuous)
    exact (he.equicontinuous χ).tendsto_of_mem_closure
      hc.continuousWithinAt (hs x hx) (hD χ)
  have he := LipschitzWith.uniformEquicontinuous
    (fun z x => ⟪P z x,Q z χ⟫_ℂ) ‖χ‖₊ (fun z => by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x x'
      rw [dist_eq_norm,← inner_sub_left,← map_sub,dist_eq_norm,mul_comm]
      simpa only [LinearIsometry.norm_map,coe_nnnorm] using
          norm_inner_le_norm (𝕜 := ℂ) (P z (x - x')) (Q z χ))
  have hc : Continuous (fun x => ⟪V x,A (V χ)⟫_ℂ) := V.continuous.inner continuous_const
  exact (he.equicontinuous ψ).tendsto_of_mem_closure hc.continuousWithinAt hx (hD ψ)

end Extension

variable {H K E X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

/-- Use a single field displacement, or the empty experiment. -/
def pulse : Option Field → EvaporationInput.Test
  | none => .identity
  | some f => .weyl f

def applyPulse (O : EvaporationField.Probes K J) (n : ℕ) :
    Option Field → EvaporationReadout.Total K (J n) ≃ₗᵢ[ℂ] EvaporationReadout.Total K (J n)
  | none => .refl ℂ _
  | some f => O.weyl n f

theorem implements (O : EvaporationField.Probes K J) (n : ℕ) (p : Option Field)
    (x : EvaporationReadout.Total K (J n)) :
    (pulse p).operator O n x = applyPulse O n p x := by cases p <;> rfl

theorem contraction (O : EvaporationField.Probes K J) (n : ℕ) (p : Option Field) :
    ‖(pulse p).operator O n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [implements,LinearIsometryEquiv.norm_map,one_mul]

/-- The free source laboratory. X is independent of the outgoing
space. No isometry out of the full collapse space is provided here.
One vector is specified for each fresh trial. -/
structure Laboratory (F : Family H) (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] where
  field : Boson E X
  particle : Hamiltonian E
  free : Hamiltonian X
  vacuum : free.Acts field.Ω 0
  evolution : ∀ t f x, free.flow.U t (field.W f x) =
    field.W (particle.flow.U t f) (free.flow.U t x)
  initial : Trial F → X
  probe : E → ℝ → Option Field
  empty : ∀ s, probe 0 s = none
  far : ∀ f, ∀ᶠ s : ℝ in atTop, (pulse (probe f s)).Far s

abbrev Index (F : Family H) := ℝ × Trial F

def generator (S : Setup H K J) (i : Index S.F) : H :=
  S.D.incoming.flow.U i.1 i.2.ψ

variable {S : Setup H K J}

theorem spans (h : S.Admissible) :
    (Submodule.span ℂ (Set.range (generator S))).topologicalClosure = ⊤ := by
  have he : Set.range (generator S) =
      {x | ∃ t : ℝ, ∃ v : Trial S.F, x = S.D.incoming.flow.U t v.ψ} := by
    ext x
    constructor
    · rintro ⟨⟨t,v⟩,rfl⟩
      exact ⟨t,v,rfl⟩
    · rintro ⟨t,v,rfl⟩
      exact ⟨(t,v),rfl⟩
  rw [he,h.dense]

theorem total (h : S.Admissible) : CyclicIsometry.Total (generator S) := by
  intro x hx
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr (spans h)
  apply hd.eq_of_inner_right ℂ
  intro y hy
  rw [inner_zero_right]
  change y ∈ Submodule.span ℂ (Set.range (generator S)) at hy
  induction hy using Submodule.span_induction with
  | mem _ h' => obtain ⟨i,rfl⟩ := h'; exact hx i
  | zero => rw [inner_zero_left]
  | add _ _ _ _ a b => rw [inner_add_left,a,b,zero_add]
  | smul _ _ _ h' => rw [inner_smul_left,h',mul_zero]

namespace Laboratory

section Readings
variable (B : Laboratory S.F E X)

def label {F : Family H} (D : Laboratory F E X) (i : Index F) :=
  D.free.flow.U i.1 (D.initial i.2)

def exposed (f : E) (z : Sample) : H →ₗᵢ[ℂ] EvaporationReadout.Total K (J z.1) :=
  (applyPulse S.O z.1 (B.probe f z.2)).toLinearIsometry.comp (incident S z)

/-- Compare matrix elements on the freely translated trials. Time
here is the positive look-back distance. Nothing is sampled in the
post-collapse radiation. -/
def Matches : Prop :=
  ∀ (f : E) (i j : Index S.F),
    Tendsto (fun z => ⟪incident S z (generator S i),B.exposed f z (generator S j)⟫_ℂ)
      Procedure.cutoffFirst.tail (𝓝 ⟪B.label i,B.field.W f (B.label j)⟫_ℂ)

theorem gram (hm : B.Matches) (i j : Index S.F) :
    ⟪generator S i,generator S j⟫_ℂ = ⟪B.label i,B.label j⟫_ℂ := by
  have ht := hm 0 i j
  have he (z) (x : H) : B.exposed 0 z x = incident S z x := by
    simp only [exposed,B.empty]
    rfl
  simp only [he,LinearIsometry.inner_map_map,B.field.zero,one_apply_eq_self] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Readings

variable {B : Laboratory S.F E X}

/-- Construct the incident isometry and its full field response. Its
target is the independent source space X. Its time-translation law
uses only the trial labels, with no endpoint or future measurement. -/
theorem Matches.identification (hm : B.Matches) (h : S.Admissible) :
    ∃ V : H →ₗᵢ[ℂ] X, (∀ i, V (generator S i) = B.label i) ∧
      (∀ t ψ, V (S.D.incoming.flow.U t ψ) = B.free.flow.U t (V ψ)) ∧
      (∀ ψ ∈ S.D.incoming.frequency.domain, B.free.energy S.c.hbar (V ψ) = S.mass ψ) ∧
      ∀ (f : E) (ψ χ : H),
        Tendsto (fun z => ⟪incident S z ψ,B.exposed f z χ⟫_ℂ)
          Procedure.cutoffFirst.tail (𝓝 ⟪V ψ,B.field.W f (V χ)⟫_ℂ) := by
  obtain ⟨V,hv⟩ := extension _ _ (total h) (B.gram hm)
  have he (t : ℝ) (ψ : H) : V (S.D.incoming.flow.U t ψ) = B.free.flow.U t (V ψ) := by
    refine CyclicIsometry.determine (total h)
      (A := V.comp (S.D.incoming.flow.U t).toLinearIsometry)
      (B := (B.free.flow.U t).toLinearIsometry.comp V) ?_ ψ
    rintro ⟨s,v⟩
    change V (S.D.incoming.flow.U t (generator S (s,v))) =
      B.free.flow.U t (V (generator S (s,v)))
    rw [hv]
    have ht := hv (t + s,v)
    simp only [generator,label,S.D.incoming.flow.add,B.free.flow.add] at ht
    exact ht
  refine ⟨V,hv,he,fun ψ hd => S.D.incoming.preserves_energy B.free S.c.hbar V he hd,?_⟩
  intro f
  refine extend (spans h) _ (incident S) (B.exposed f) V (B.field.W f) ?_
  intro i j
  rw [hv,hv]
  exact hm f i j

/-- One field displacement, chosen separately for each pair of rays,
suffices. The signal margin is independent of the regulator and the
look-back distance. -/
theorem Matches.distinguishes (hm : B.Matches) (h : S.Admissible)
    (ψ χ : H) (hu : ‖ψ‖ = 1) (hne : ¬ ∃ c : ℂ, χ = c • ψ) :
    ∃ (f : E) (δ : ℝ), 0 < δ ∧ ∀ᶠ s : ℝ in atTop,
      (pulse (B.probe f s)).Far s ∧ ∀ᶠ n : ℕ in atTop,
        δ ≤ dist (mean S.O (incident S) (pulse (B.probe f s)) ψ (n,s))
          (mean S.O (incident S) (pulse (B.probe f s)) χ (n,s)) := by
  obtain ⟨V,_,_,_,hm'⟩ := hm.identification h
  have hψ : V ψ ≠ 0 := by
    intro hz
    have hg := V.norm_map ψ
    rw [hz,norm_zero,hu] at hg
    exact zero_ne_one hg
  have hex : ∃ f, ⟪V ψ,B.field.W f (V ψ)⟫_ℂ ≠ ⟪V χ,B.field.W f (V χ)⟫_ℂ := by
    by_contra! he
    obtain ⟨c,hc⟩ := B.field.same_ray hψ he
    exact hne ⟨c,V.injective (hc.trans (map_smul V c ψ).symm)⟩
  obtain ⟨f,hf⟩ := hex
  have ht (x : H) : Tendsto
      (fun z : Sample => mean S.O (incident S) (pulse (B.probe f z.2)) x z)
      Procedure.cutoffFirst.tail (𝓝 ⟪V x,B.field.W f (V x)⟫_ℂ) := by
    simp only [mean,implements]
    exact hm' f x x
  have hp := dist_pos.mpr hf
  have he := ((ht ψ).dist (ht χ)).eventually_const_lt (half_lt_self hp)
  rw [Procedure.tail,eventually_map,eventually_curry_iff] at he
  refine ⟨f,_,half_pos hp,?_⟩
  filter_upwards [B.far f,he] with s hs hdist
  exact ⟨hs,hdist.mono fun _ h' => h'.le⟩

theorem Matches.visible (hm : B.Matches) (h : S.Admissible) : Visible S := by
  intro ψ χ hu _ hne
  obtain ⟨f,δ,hd,ht⟩ := hm.distinguishes h ψ χ hu hne
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht] with s hs
  exact ⟨pulse (B.probe f s),hs.1,hs.2.mono fun n hn => ⟨contraction _ _ _,hn⟩⟩

theorem Matches.histories (hm : B.Matches) (h : S.Admissible) :
    Separates S.O (actual S) :=
  (visible_iff h.past).mp (hm.visible h)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {C : Laboratory S.F E Y}

omit [CompleteSpace H] in
theorem vacuum_fixed {F : Family H} (D : Laboratory F E X) (t : ℝ) :
    D.free.flow.U t D.field.Ω = D.field.Ω := by
  obtain ⟨h,h₀⟩ := D.vacuum
  have hd (s : ℝ) : HasDerivAt (fun u => D.free.flow.U u D.field.Ω) 0 s := by
    simpa only [h₀,map_zero,smul_zero] using D.free.equation ⟨_,h⟩ s
  simpa only [D.free.flow.zero] using is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

omit [CompleteSpace H] in
/-- The free comparison clock is fixed by the one-particle flow and
the displacement algebra. -/
theorem clock {F : Family H} (D : Laboratory F E X) (G : Laboratory F E Y)
    (hp : D.particle = G.particle) (U : X ≃ₗᵢ[ℂ] Y) (h₀ : U D.field.Ω = G.field.Ω)
    (hw : ∀ f x, U (D.field.W f x) = G.field.W f (U x)) (t : ℝ) (x : X) :
    U (D.free.flow.U t x) = G.free.flow.U t (U x) := by
  refine CyclicIsometry.determine D.field.cyclic
    (A := U.toLinearIsometry.comp (D.free.flow.U t).toLinearIsometry)
    (B := (G.free.flow.U t).toLinearIsometry.comp U.toLinearIsometry) ?_ x
  intro f
  change U (D.free.flow.U t (D.field.W f D.field.Ω)) =
    G.free.flow.U t (U (D.field.W f D.field.Ω))
  rw [D.evolution,D.vacuum_fixed,hw,h₀,hw,h₀,G.evolution,G.vacuum_fixed,hp]

/-- Two free laboratories calibrated by the same single pulses
cannot relabel different trials by independent phases. -/
theorem Matches.unique (hm : B.Matches) (hn : C.Matches) (h : S.Admissible)
    (hp : B.probe = C.probe) (ht : B.particle = C.particle) :
    ∃ U : X ≃ₗᵢ[ℂ] Y, U B.field.Ω = C.field.Ω ∧
      (∀ f x, U (B.field.W f x) = C.field.W f (U x)) ∧
      (∀ t x, U (B.free.flow.U t x) = C.free.flow.U t (U x)) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, U (B.label i) = c • C.label i := by
  obtain ⟨U,⟨h₀,hw⟩,_⟩ := B.field.identify C.field
  obtain ⟨V,hv,_,_,hv'⟩ := hm.identification h
  obtain ⟨W,hw',_,_,hw''⟩ := hn.identification h
  let T := U.toLinearIsometry.comp V
  have he (f : E) (ψ χ : H) :
      ⟪T ψ,C.field.W f (T χ)⟫_ℂ = ⟪W ψ,C.field.W f (W χ)⟫_ℂ := by
    change ⟪U (V ψ),C.field.W f (U (V χ))⟫_ℂ = _
    rw [← hw,U.inner_map_map]
    have h₁ := hv' f ψ χ
    have h₂ := hw'' f ψ χ
    simp only [exposed,hp] at h₁ h₂
    exact tendsto_nhds_unique h₁ h₂
  obtain ⟨v,_⟩ := h.pairs 0
  obtain ⟨c,hc,hc'⟩ := C.field.phase_unique v.unit T W he
  refine ⟨U,h₀,hw,clock B C ht U h₀ hw,c,hc,?_⟩
  intro i
  rw [← hv,← hw']
  exact hc' (generator S i)

end Laboratory
end
end FromAxioms.EvaporationSource
