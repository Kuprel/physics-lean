import FromAxioms.MomentumSpectrum
import FromAxioms.HaarOrbit

/-!
# Irreducibility on a momentum shell

Translation coefficients separate momenta. An orthogonal vector to an
invariant subspace must therefore be pointwise orthogonal to every
transport of a nonzero member. Haar transport and continuity give all
the little-group rotations at the chosen pair of momenta.
-/

namespace FromAxioms.SpinIrrep
open MeasureTheory Filter Wigner SpinFrame SpinPoincare SpinOrbit SpinWave SpinPower
open FrameChange HaarOrbit MomentumSpectrum
open scoped InnerProductSpace
noncomputable section

variable {m : ℝ} {k : Shell m} {μ : Measure (Shell m)} {L : Section k}

structure Model (L : Section k) (μ : Measure (Shell m)) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ
  U : Rep μ V
  D : Little k →* Module.End ℂ V
  cont : Continuous (fun z : Little k × V => D z.1 z.2)
  law : TranslationLaw U
  frame : ∀ (A : Spinor) (f : Lp V 2 μ), ∀ᵐ p ∂μ,
    (U ⟨0,A⟩ f) p = D (residual L p A) (f (A⁻¹ • p))

def massiveModel (hm : 0 < m) (n : ℕ) :
    Model (restFrames hm) (ShellMeasure.massive hm) (space n) where
  inv := ShellMeasure.massive_invariant hm
  U := ParticleHilbert.massive hm n
  D := spin hm n
  cont := ParticleHilbert.spin_cont hm n
  law := massive_law hm n
  frame := by
    intro A f
    filter_upwards [ParticleHilbert.massive_ae hm n ⟨0,A⟩ f] with p e
    rw [e]
    exact (congrArg (fun z : ℂ => z • spin hm n (residual (restFrames hm) p A)
      (f (A⁻¹ • p))) (phase_zero p)).trans (one_smul ℂ _)

def lightModel (n : ℤ) : Model lightFrames ShellMeasure.light ℂ where
  inv := ShellMeasure.light_invariant
  U := ParticleHilbert.light n
  D := helicity n
  cont := ParticleHilbert.helicity_cont n
  law := light_law n
  frame := by
    intro A f
    filter_upwards [ParticleHilbert.light_ae n ⟨0,A⟩ f] with p e
    rw [e]
    exact (congrArg (fun z : ℂ => z • helicity n (residual lightFrames p A)
      (f (A⁻¹ • p))) (phase_zero p)).trans (one_smul ℂ _)

theorem measurable_residual (L : Section k) :
    Measurable (fun z : Spinor × Shell m => residual L z.2 z.1) := by
  have e : Measurable (fun z : Spinor × Shell m => (residual L z.2 z.1).1) := by
    simp only [residual_value]
    exact ((L.borel.comp measurable_snd).inv.mul measurable_fst).mul
      (L.borel.comp (continuous_fst.inv.smul continuous_snd).measurable)
  exact e.subtype_mk

def Irreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : Rep μ V) : Prop :=
  ∀ S : Submodule ℂ (Lp V 2 μ), IsClosed (S : Set (Lp V 2 μ)) →
    (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Simple (D : Little k →* Module.End ℂ V) : Prop :=
  ∀ S : Submodule ℂ V, (∀ h, ∀ x ∈ S, D h x ∈ S) → S = ⊥ ∨ S = ⊤

def Cyclic (D : Little k →* Module.End ℂ V) : Prop :=
  ∀ v w : V, w ≠ 0 → (∀ h, inner ℂ v (D h w) = 0) → v = 0

theorem cyclic {D : Little k →* Module.End ℂ V} (simple : Simple D) : Cyclic D := by
  intro v w hw orth
  let T : Submodule ℂ V :=
    { carrier := {x | ∀ h, inner ℂ v (D h x) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy h
        rw [map_add,inner_add_right,hx,hy,add_zero]
      smul_mem' := by
        intro c x hx h
        rw [map_smul,inner_smul_right,hx,mul_zero] }
  have stable : ∀ g, ∀ x ∈ T, D g x ∈ T := by
    intro g x hx h
    simpa only [map_mul,Module.End.mul_apply] using hx (h*g)
  have top := (simple T stable).resolve_left (T.ne_bot_iff.mpr ⟨w,orth,hw⟩)
  have mem : v ∈ T := top.symm ▸ Submodule.mem_top
  have e := mem (1 : Little k)
  rw [map_one,Module.End.one_apply] at e
  exact inner_self_eq_zero.mp e

theorem scalar_simple {D : Little k →* Module.End ℂ ℂ} : Simple D := by
  intro S _
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨v,hv,nz⟩ := S.ne_bot_iff.mp h
  right
  apply eq_top_iff.mpr
  intro z _
  simpa only [smul_eq_mul,div_mul_cancel₀ z nz] using S.smul_mem (z/v) hv

variable (M : Model L μ V)

def coeff (f g : Lp V 2 μ) (p q : Shell m) (h : Little k) :=
  inner ℂ (f p) (M.D h (g q))

theorem coeff_cont (f g : Lp V 2 μ) (p q : Shell m) :
    Continuous (coeff M f g p q) :=
  continuous_const.inner (M.cont.comp (continuous_id.prodMk continuous_const))

variable [SecondCountableTopology V]

theorem coeff_measurable (f g : Lp V 2 μ) :
    Measurable (fun z : Spinor × Shell m =>
      coeff M f g z.2 (z.1⁻¹ • z.2) (residual L z.2 z.1)) := by
  let _ := _root_.borel V
  have : BorelSpace V := ⟨rfl⟩
  exact ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).inner
    (M.cont.measurable.comp ((measurable_residual L).prodMk
      ((Lp.stronglyMeasurable g).measurable.comp (continuous_fst.inv.smul continuous_snd).measurable)))

variable [SFinite μ] [CompleteSpace V]

/-- Irreducibility of the full induced Hilbert space action, including
all translations, boosts and spatial rotations. -/
theorem induced_irreducible (cyc : Cyclic M.D) : Irreducible M.U := by
  intro S closed stable
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨f,hf,nz⟩ := S.ne_bot_iff.mp h
  right
  let : CompleteSpace S := closed.completeSpace_coe
  let : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro g hg
  change g = 0
  have base (A : Spinor) : ∀ᵐ p ∂μ, coeff M g f p (A⁻¹ • p) (residual L p A) = 0 := by
    let w := M.U ⟨0,A⟩ f
    have hw : w ∈ S := stable _ _ hf
    have e := MomentumSpectrum.orthogonal M.law g w
      (fun t => (S.mem_orthogonal' g).mp hg _ (stable _ _ hw)) (by
        intro t
        have cancel : M.U (translate t)⁻¹ (M.U (translate t) g) = g := by
          change (M.U (translate t)⁻¹ * M.U (translate t)) g = g
          rw [← map_mul,inv_mul_cancel,map_one]
          rfl
        rw [← (M.U (translate t)⁻¹).inner_map_map,cancel]
        exact (S.mem_orthogonal g).mp hg _ (stable _ _ hw))
    filter_upwards [e,M.frame A f] with p hp he
    exact (congrArg (inner ℂ (g p)) he.symm).trans hp
  have e := all_fiber L (fun p q h => coeff M g f p q h = 0)
    (fun p q => isClosed_eq (coeff_cont M g f p q) continuous_const)
    (coeff_measurable M g f (measurableSet_singleton 0)) base
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero V 2 μ).symm
  filter_upwards [e] with p hp
  obtain ⟨A,ha,n⟩ := hit L M.inv f nz p hp
  exact cyc _ _ n ha

theorem massive_cyclic (hm : 0 < m) (n : ℕ) :
    Cyclic (V := space n) (massiveModel hm n).D := by
  apply cyclic
  exact SpinWeights.irreducible hm

theorem massive_irreducible (hm : 0 < m) (n : ℕ) :
    Irreducible (μ := ShellMeasure.massive hm) (V := space n) (massiveModel hm n).U :=
  induced_irreducible (V := space n) (massiveModel hm n) (massive_cyclic hm n)

theorem light_irreducible (n : ℤ) : Irreducible (ParticleHilbert.light n) :=
  induced_irreducible (lightModel n) (cyclic scalar_simple)

end
end FromAxioms.SpinIrrep
