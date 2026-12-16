import FromAxioms.SpinorGraph

/-!
# The maximal domain in Fourier space

The adjoint graph can be recovered pointwise using compactly supported
tests in momentum space. These are allowed because the physical space
test identity has already been extended to Schwartz packets.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv
open Submodule
variable {A : Coeff} {x y : Space}

def Hermitian (A : Coeff) :=
  ∀ k v w, ⟪multiplier A k v,w⟫_ℂ = ⟪v,multiplier A k w⟫_ℂ

def Acts (A : Coeff) (x y : Space) :=
  ∀ᵐ k ∂(volume : Measure X), (𝓕 y) k = multiplier A k ((𝓕 x) k)

theorem embed_fourier (φ : Packet) : 𝓕 (embed φ) = embed (𝓕 φ) :=
  SchwartzMap.toLp_fourier_eq φ

theorem acts_packet (A : Coeff) (φ : Packet) : Acts A (embed φ) (embed (h A φ)) := by
  rw [Acts,embed_fourier,embed_fourier]
  filter_upwards [embed_ae (𝓕 φ),embed_ae (𝓕 (h A φ))] with k hk hl
  rw [hk,hl,transform]

theorem acts_pair (ha : Hermitian A) {x' y' : Space} (h : Acts A x y) (h' : Acts A x' y') :
    ⟪y,x'⟫_ℂ = ⟪x,y'⟫_ℂ := by
  rw [← Lp.inner_fourier_eq y,← Lp.inner_fourier_eq x,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,h'] with k hk hk'
  rw [hk,hk',ha k]

theorem local_inner {f : X → S} (hf : Continuous f) (g : Space) :
    LocallyIntegrable (fun k => ⟪f k,g k⟫_ℂ) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hg := ((Lp.memLp g).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  refine (hg.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.inner (Lp.stronglyMeasurable g).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with k hk
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC k hk) (norm_nonneg _))

theorem momentum_tests (hp : (x,y) ∈ (graph A).adjoint) (φ : Packet) :
    (∫ k, ⟪multiplier A k (φ k),(𝓕 x) k⟫_ℂ) = ∫ k, ⟪φ k,(𝓕 y) k⟫_ℂ := by
  have hh := test_all hp (𝓕⁻ φ)
  rw [← Lp.inner_fourier_eq _ x,← Lp.inner_fourier_eq _ y,embed_fourier,
    embed_fourier,pairing,pairing] at hh
  simpa only [transform,FourierTransform.fourier_fourierInv_eq] using hh

theorem momentum_component (hp : (x,y) ∈ (graph A).adjoint) (v : S) :
    ∀ᵐ k ∂(volume : Measure X), ⟪multiplier A k v,(𝓕 x) k⟫_ℂ = ⟪v,(𝓕 y) k⟫_ℂ := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (local_inner ((mult_cont A).clm_apply continuous_const) _)
    (local_inner continuous_const _) ?_
  intro g hg hc
  have hc' : HasCompactSupport (fun k => g k • v) := hc.smul_right (f' := fun _ => v)
  let φ := hc'.toSchwartzMap (hg.smul contDiff_const)
  have he (k : X) : φ k = (g k : ℂ) • v := (Complex.coe_smul _ _).symm
  simpa only [he,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]
    using momentum_tests hp φ

theorem maximal (ha : Hermitian A) (hp : (x,y) ∈ (graph A).adjoint) : Acts A x y := by
  have hall := ae_all_iff.mpr (fun i : Fin 4 => momentum_component hp (EuclideanSpace.single i 1))
  filter_upwards [hall] with k hk
  ext i
  have he := hk i
  rw [ha k,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left] at he
  simpa using he.symm


theorem adjoint_iff (ha : Hermitian A) :
    (x,y) ∈ (graph A).adjoint ↔ Acts A x y := by
  refine ⟨maximal ha,fun hp => (mem_adjoint_iff _ _).mpr ?_⟩
  rintro a b ⟨φ,_,he⟩
  rw [op_eq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact sub_eq_zero.mpr (acts_pair ha (acts_packet A _) hp)

def minimal (A : Coeff) : Space →ₗ.[ℂ] Space := (graph A).toLinearPMap
def H (A : Coeff) := (minimal A).closure

theorem self_adjoint (ha : Hermitian A) :
    (minimal A).graph = graph A ∧ (minimal A).IsClosable ∧
      (H A).graph = (graph A).adjoint ∧ IsSelfAdjoint (H A) := by
  apply essential (dense_graph A)
  · rintro ⟨x,y⟩ ⟨φ,_,he⟩
    rw [op_eq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact (adjoint_iff ha).mpr (acts_packet A φ)
  · rintro ⟨x,y⟩ hp
    apply (mem_adjoint_iff _ _).mpr
    exact fun a b hab => sub_eq_zero.mpr (acts_pair ha (maximal ha hab) (maximal ha hp))

theorem domain_action (ha : Hermitian A) :
    (x,y) ∈ (H A).graph ↔ Acts A x y := by
  rw [(self_adjoint ha).2.2.1,adjoint_iff ha]

theorem test_domain (ha : Hermitian A) :
    x ∈ (minimal A).domain ↔
      ∃ f : X → S, ∃ hc : HasCompactSupport f, ∃ hs : ContDiff ℝ ∞ f,
        embed (hc.toSchwartzMap hs) = x := by
  rw [LinearPMap.mem_domain_iff,(self_adjoint ha).1]
  constructor
  · rintro ⟨_,φ,hc,he⟩
    exact ⟨φ,hc,φ.smooth ⊤,(Prod.mk.inj he).1⟩
  · rintro ⟨f,hc,hs,rfl⟩
    exact ⟨_,member A _ hc⟩


end
end FromAxioms.DiracHamiltonian
