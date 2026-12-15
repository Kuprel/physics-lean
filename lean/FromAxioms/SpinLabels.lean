import FromAxioms.ShellPackets

/-!
# Equivalence of the massive and finite helicity representations

An intertwiner preserves the momentum distribution of every vector.
Polarization gives equality of local inner products. Comparing packets
supported in a common finite region detects the dimension of the spin
space. On the light cone one also needs the phase of a little-group
rotation to distinguish signed helicities.
-/

namespace FromAxioms.SpinLabels
open MeasureTheory Filter Wigner SpinFrame SpinPoincare MomentumSpectrum
open SpinIrrep ShellPackets HaarOrbit FrameChange
noncomputable section

variable {m l : ℝ} {μ : Measure (Shell m)} {ν : Measure (Shell l)}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def Equivalent (U : Rep μ V) (R : Rep ν W) : Prop :=
  ∃ T : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 ν, ∀ g f, T (U g f) = R g (T f)

theorem reverse {U : Rep μ V} {R : Rep ν W} (e : Equivalent U R) : Equivalent R U := by
  obtain ⟨T,h⟩ := e
  refine ⟨T.symm,fun g f => T.injective ?_⟩
  rw [T.apply_symm_apply,h,T.apply_symm_apply]

theorem transport {U : Rep μ V} {R : Rep ν W} (hu : TranslationLaw U)
    (hr : TranslationLaw R) {T : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 ν}
    (h : ∀ g f, T (U g f) = R g (T f)) (f : Lp V 2 μ) :
    distribution f = distribution (T f) := by
  apply same_distribution hu hr
  intro a
  rw [← h,T.inner_map_map]

theorem pointwise {U : Rep μ V} {R : Rep μ W} (hu : TranslationLaw U)
    (hr : TranslationLaw R) {T : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 μ}
    (h : ∀ g f, T (U g f) = R g (T f)) (f g : Lp V 2 μ) :
    ∀ᵐ p ∂μ, inner ℂ (f p) (g p) = inner ℂ (T f p) (T g p) := by
  have aux (c : ℂ) : ∀ᵐ p ∂μ,
      ‖f p + c • g p‖ = ‖T f p + c • T g p‖ ∧
      ‖f p - c • g p‖ = ‖T f p - c • T g p‖ := by
    have plus := norm_ae (transport hu hr h (f + c • g))
    have minus := norm_ae (transport hu hr h (f - c • g))
    rw [map_add,map_smul] at plus
    rw [map_sub,map_smul] at minus
    filter_upwards [plus,minus,Lp.coeFn_add f (c • g),Lp.coeFn_sub f (c • g),Lp.coeFn_smul c g,
      Lp.coeFn_add (T f) (c • T g),Lp.coeFn_sub (T f) (c • T g),Lp.coeFn_smul c (T g)]
      with p a b c₁ c₂ c₃ d₁ d₂ d₃
    simpa only [c₁,c₂,c₃,d₁,d₂,d₃,Pi.add_apply,Pi.sub_apply,Pi.smul_apply] using And.intro a b
  filter_upwards [aux 1,aux (RCLike.I : ℂ)] with p a b
  simp only [one_smul] at a
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four,a.1,a.2,b.1,b.2]

theorem rank_le [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {U : Rep μ V} {R : Rep μ W} (r : Region μ) (hu : TranslationLaw U)
    (hr : TranslationLaw R) (e : Equivalent U R) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W := by
  obtain ⟨T,h⟩ := e
  obtain ⟨s,hs,hp,hf⟩ := r
  let b := stdOrthonormalBasis ℂ V
  let f := fun i => indicatorConstLp 2 hs hf.ne (b i)
  have a : ∀ᵐ p ∂μ, ∀ i, p ∈ s → f i p = b i := ae_all_iff.mpr fun _ =>
    indicatorConstLp_coeFn_mem
  have q : ∀ᵐ p ∂μ, ∀ i j, inner ℂ (f i p) (f j p) =
      inner ℂ (T (f i) p) (T (f j) p) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => pointwise hu hr h _ _
  obtain ⟨p,mem,eq,pair⟩ := inside hp (a.and q)
  have orth : Orthonormal ℂ (fun i => T (f i) p) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [← pair,eq i mem,eq j mem]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  simpa using orth.linearIndependent.fintype_card_le_finrank

theorem same_mass {U : Rep μ V} {R : Rep ν W} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hu : TranslationLaw U) (hr : TranslationLaw R)
    (packet : ∃ f : Lp V 2 μ, f ≠ 0) (e : Equivalent U R) : m = l := by
  obtain ⟨T,h⟩ := e
  obtain ⟨f,nz⟩ := packet
  exact mass_unique hm hl nz (transport hu hr h f)

theorem massive_iff (hm : 0 < m) (hl : 0 < l) (a b : ℕ) :
    Equivalent (μ := ShellMeasure.massive hm) (ν := ShellMeasure.massive hl)
      (V := SpinPower.space a) (W := SpinPower.space b)
      (massiveModel hm a).U (massiveModel hl b).U ↔ m = l ∧ a = b := by
  constructor
  · intro e
    have he := same_mass hm.le hl.le (massiveModel hm a).law (massiveModel hl b).law
      (rest_packet hm a) e
    subst l
    have h := le_antisymm
      (rank_le (rest_region hm) (massiveModel hm a).law (massiveModel hm b).law e)
      (rank_le (rest_region hm) (massiveModel hm b).law (massiveModel hm a).law (reverse e))
    rw [SpinPower.states,SpinPower.states] at h
    exact ⟨rfl,Nat.succ.inj h⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨LinearIsometryEquiv.refl ℂ _,fun _ _ => rfl⟩

theorem massive_not_light (hm : 0 < m) (n : ℕ) (a : ℤ) :
    ¬ Equivalent (μ := ShellMeasure.massive hm) (V := SpinPower.space n)
      (massiveModel hm n).U (ParticleHilbert.light a) :=
  fun e => hm.ne' (same_mass hm.le le_rfl (massiveModel hm n).law (light_law a)
    (rest_packet hm n) e)

theorem common_coeff [SFinite μ] [SecondCountableTopology V] [SecondCountableTopology W]
    {k : Shell m} {L : Section k} (M : Model L μ V) (N : Model L μ W)
    (packet : ∃ f : Lp V 2 μ, f ≠ 0) (e : Equivalent M.U N.U) :
    ∃ (v w : V) (x y : W), v ≠ 0 ∧ w ≠ 0 ∧
      ∀ h, inner ℂ v (M.D h w) = inner ℂ x (N.D h y) := by
  obtain ⟨T,ht⟩ := e
  obtain ⟨f,nz⟩ := packet
  have base (A : Spinor) : ∀ᵐ p ∂μ, coeff M f f p (A⁻¹ • p) (residual L p A) =
      coeff N (T f) (T f) p (A⁻¹ • p) (residual L p A) := by
    have a := pointwise M.law N.law ht f (M.U ⟨0,A⟩ f)
    rw [ht] at a
    filter_upwards [a,M.frame A f,N.frame A (T f)] with p h i j
    rw [i,j] at h
    exact h
  have a := all_fiber L (fun p q h => coeff M f f p q h = coeff N (T f) (T f) p q h)
    (fun p q => isClosed_eq (coeff_cont M _ _ p q) (coeff_cont N _ _ p q))
    (measurableSet_eq_fun (coeff_measurable M f f) (coeff_measurable N (T f) (T f))) base
  by_contra no
  apply nz
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero V 2 μ).symm
  filter_upwards [a] with p hp
  obtain ⟨A,eq,ne⟩ := hit L M.inv f nz p hp
  by_contra h
  exact no ⟨_,_,_,_,h,ne,eq⟩

theorem spin_phase (a : ℤ) (t : ℝ) (z : ℂ) :
    (lightModel a).D (SpinLittle.move 0 0 t) z =
      Complex.exp (-((a:ℂ)/2*t)*Complex.I) * z := by
  have h : HelicityCover.spin a (HelicityCover.translation 0 0) = 1 := by
    change (1 : ℂˣ) ^ (-a) = 1
    exact one_zpow _
  change SpinWave.helicity a _ _ = _
  rw [SpinWave.helicity_apply,SpinLittle.identify_move,map_mul,h,one_mul,HelicityCover.spin_turn]

theorem light_iff (a b : ℤ) :
    Equivalent (ParticleHilbert.light a) (ParticleHilbert.light b) ↔ a = b := by
  constructor
  · intro e
    obtain ⟨v,w,x,y,hv,hw,h⟩ := common_coeff (lightModel a) (lightModel b) light_packet e
    have i := h 1
    rw [map_one,map_one,Module.End.one_apply,Module.End.one_apply] at i
    have ne : inner ℂ v w ≠ 0 := by
      rw [RCLike.inner_apply']
      exact mul_ne_zero ((map_ne_zero _).mpr hv) hw
    by_contra hn
    let t := 2*Real.pi / ((b:ℝ)-a)
    have diff : (b:ℂ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)
    have neg : Complex.exp (-((a:ℂ)/2*t)*Complex.I) =
        -Complex.exp (-((b:ℂ)/2*t)*Complex.I) := by
      rw [← neg_one_mul (Complex.exp _),← Complex.exp_pi_mul_I,← Complex.exp_add]
      congr 1
      unfold t
      push_cast
      field_simp
      ring
    have q := h (SpinLittle.move 0 0 t)
    rw [spin_phase,spin_phase,← smul_eq_mul _ w,← smul_eq_mul _ y,inner_smul_right,inner_smul_right,
      ← i,neg] at q
    exact neg_ne_self.mpr (Complex.exp_ne_zero _) (mul_right_cancel₀ ne q)
  · rintro rfl
    exact ⟨LinearIsometryEquiv.refl ℂ _,fun _ _ => rfl⟩

end
end FromAxioms.SpinLabels
