import math.SpacelikeBoundary

/-!
# Operator spin-statistics from vacuum norms

Only diagonal spectral integrals are required of the vacuum states.
Polarization gives both orderings. One real separated pair per component suffices. Two integrable functions never
form such a pair. Delta functions at one transverse point can. `SpacetimeFields` allows ordinary test functions.
The adjoint component uses its own measure. The conclusion holds on
the entire domain and for every spacelike pair.
-/
namespace Theory.SpectralFields
open MeasureTheory Filter Topology LorentzSpectrum SpectralBoost SpacelikeSmearing
  InteractingStatistics
noncomputable section

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F]

theorem polarization (X : F →ₗ[ℂ] H) (Y : F →ₗ[ℂ] Four → ℂ) (μ : Measure Four)
    (hi : ∀ f, Integrable (fun p => ‖Y f p‖^2) μ)
    (hn : ∀ f, ‖X f‖^2 = ∫ p, ‖Y f p‖^2 ∂μ) (f g : F) :
    inner ℂ (X f) (X g) = ∫ p, inner ℂ (Y f p) (Y g p) ∂μ := by
  let j : ℂ := RCLike.I
  let N := fun (f : F) (p : Four) => ((‖Y f p‖^2:ℝ):ℂ)
  have hh (f) : Integrable (N f) μ := (hi f).ofReal
  have e (p : Four) : inner ℂ (Y f p) (Y g p) =
      (N (f+g) p - N (f-g) p + (N (f-j • g) p - N (f+j • g) p)*j)/4 := by
    simp only [inner_eq_sum_norm_sq_div_four,N,map_add,map_sub,map_smul,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Complex.ofReal_pow,j]
    rfl
  have eq (f) : (∫ p, N f p ∂μ) = (↑‖X f‖ : ℂ)^2 := by
    rw [← Complex.ofReal_pow,hn,← integral_complex_ofReal]
  have diff (u v) : Integrable (fun p => N u p - N v p) μ := (hh u).sub (hh v)
  simp_rw [e]
  rw [integral_div,integral_add (diff _ _) ((diff _ _).mul_const _),
    integral_mul_const,integral_sub (hh _) (hh _),integral_sub (hh _) (hh _)]
  simp only [eq,map_sub,map_add,map_smul,inner_eq_sum_norm_sq_div_four,j]
  rfl

variable {n : ℕ} (φ : Field ι F H n)

/-- Linearity of the state created from the vacuum and of the test
Fourier transform. No boundedness is imposed on the operators. -/
structure LinearTests where
  states : ι → F →ₗ[ℂ] H
  state : ∀ i f, states i f = φ.X i f φ.Ω
  fourier : F →ₗ[ℂ] Four → ℂ
  transform : ∀ f, fourier f = φ.fourier f
  finite : ∀ i f, Integrable (fun p => ‖φ.fourier f p‖^2) (φ.S i).μ

/-- The test pair is specified independently of the spectrum by its separation profile. The profile does not depend on
the transverse momentum, so two integrable functions never form a pair. Delta functions at one transverse point can.
The projected axis is chosen to make the boost weight nonnegative. No vacuum expectation values occur in this data. -/
structure Pair (i : ι) where
  f : F
  g : F
  real_f : φ.conj f = f
  real_g : φ.conj g = g
  spacelike : φ.sep f g
  test : Test
  profile : ∀ p, inner ℂ (φ.fourier f p) (φ.fourier g p) =
    transform test 1 0 (axis (φ.up i) (φ.down i) p)

private theorem reverse (J : Test) (p : Mom) :
    starRingEnd ℂ (transform J 1 0 p) = transform J (-1) 0 p := by
  rw [transform,transform,← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [wave,← Complex.exp_conj,map_sub,map_mul,map_add,map_neg,
    Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring

variable (L : LinearTests φ)

include L in
theorem two_point (i : ι) (f g : F) (J : Test) (s : ℝ)
    (h : ∀ p, inner ℂ (φ.fourier f p) (φ.fourier g p) =
      transform J s 0 (axis (φ.up i) (φ.down i) p)) :
    inner ℂ (φ.X i f φ.Ω) (φ.X i g φ.Ω) = reading J (projected (φ.S i)) s 0 := by
  have hp := polarization (L.states i) L.fourier (φ.S i).μ
    (by simpa only [L.transform] using L.finite i)
    (by simpa only [L.transform,L.state] using φ.norm i) f g
  simp only [L.state,L.transform,h] at hp
  rw [hp,reading]
  have hm : Continuous (Function.uncurry (wave s 0)) := by
    unfold Function.uncurry wave
    fun_prop
  exact (integral_map (measurable_axis _ _).aemeasurable
    (hm.aestronglyMeasurable (μ := (projected (φ.S i)).μ.prod J.σ)).integral_prod_right').symm

variable (involution : ∀ i, φ.adj (φ.adj i) = i)
    (upper : ∀ i, φ.up (φ.adj i) = φ.up i)
    (lower : ∀ i, φ.down (φ.adj i) = φ.down i)

include L involution upper lower in
theorem sign {z : ℂ} (hl : localAt φ.X φ.sep z) (i : ι) (v : F)
    (hv : φ.X i v ≠ 0) (P : Pair φ i) : z = (-1)^n := by
  have h₁ := two_point φ L i P.f P.g P.test 1 P.profile
  have h₂ := two_point φ L (φ.adj i) P.g P.f P.test (-1) (by
    intro p
    rw [upper,lower,← inner_conj_symm,P.profile,reverse])
  have he (j k : ι) (f g : F) (h : φ.sep f g) (hf : φ.conj f = f) (hg : φ.conj g = g) :
      inner ℂ (φ.X (φ.adj j) f φ.Ω) (φ.X k g φ.Ω) =
        z * inner ℂ (φ.X (φ.adj k) g φ.Ω) (φ.X j f φ.Ω) := by
    have hx := congrArg (fun A : Module.End ℂ H => inner ℂ φ.Ω (A φ.Ω)) (hl j k f g h)
    simpa only [Module.End.mul_apply,LinearMap.smul_apply,inner_smul_right,
      φ.adjoint,hf,hg] using hx
  have h := he (φ.adj i) i P.f P.g P.spacelike P.real_f P.real_g
  have k := he i (φ.adj i) P.g P.f (φ.symm _ _ P.spacelike) P.real_g P.real_f
  rw [involution,h₁,h₂] at h k
  let T : Data (φ.up i) (φ.down i) :=
    ⟨(φ.S (φ.adj i)).μ,(φ.S (φ.adj i)).support,(φ.S (φ.adj i)).growth,
      by simpa only [upper,lower] using (φ.S (φ.adj i)).real_boost⟩
  have eq : (projected (φ.S (φ.adj i))).μ = (projected T).μ := by
    change Measure.map (axis (φ.up (φ.adj i)) (φ.down (φ.adj i))) _ =
      Measure.map (axis (φ.up i) (φ.down i)) _
    exact congrArg (fun f => Measure.map f T.μ)
      (show axis (φ.up (φ.adj i)) (φ.down (φ.adj i)) = axis (φ.up i) (φ.down i)
        by rw [upper,lower])
  have hr : reading P.test (projected (φ.S (φ.adj i))) (-1) 0 =
      reading P.test (projected T) (-1) 0 := by rw [reading,reading,eq]
  rw [hr] at h k
  have hz := SpacelikeBoundary.exchange P.test (φ.S i) T (signal φ hl i v hv) z h k
  obtain ⟨r,hr⟩ := φ.rank i
  rwa [hr,pow_add,pow_mul,neg_one_sq,one_pow,mul_one] at hz

include L involution upper lower in
/-- MapID general-spin-statistics. Only the component witnessing
nontriviality needs a test pair. No condition on higher correlation
functions, on a boundary limit or on the modulus of z is used. -/
theorem general_spin_statistics (active : ∃ i v, φ.X i v ≠ 0 ∧ Nonempty (Pair φ i))
    (locality : ∃ z, localAt φ.X φ.sep z) (z : ℂ) :
    localAt φ.X φ.sep z ↔ z = (-1)^n := by
  obtain ⟨i,v,hv,⟨P⟩⟩ := active
  obtain ⟨c,hc⟩ := locality
  have h (w : ℂ) (hw : localAt φ.X φ.sep w) := sign φ L involution upper lower hw i v hv P
  exact ⟨h z,fun hz => hz.symm ▸ h c hc ▸ hc⟩

include L involution upper lower in
theorem every_pair (active : ∃ i v, φ.X i v ≠ 0 ∧ Nonempty (Pair φ i))
    (locality : ∃ z, localAt φ.X φ.sep z) (i j : ι) (f g : F) (sep : φ.sep f g) :
    (Even n → φ.X i f * φ.X j g = φ.X j g * φ.X i f) ∧
    (Odd n → φ.X i f * φ.X j g = -(φ.X j g * φ.X i f)) := by
  have h := (general_spin_statistics φ L involution upper lower active locality _).mpr rfl i j f g sep
  exact ⟨fun he => by simpa only [he.neg_one_pow,one_smul] using h,
    fun ho => by simpa only [ho.neg_one_pow,neg_one_smul] using h⟩

end
end Theory.SpectralFields
