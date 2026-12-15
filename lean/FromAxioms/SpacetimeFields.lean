import FromAxioms.SpectralFields

/-!
# Four-dimensional tests for the spin-statistics theorem

The two real test functions can have transverse extent. Their transverse
Fourier product is a normalized bounded profile evaluated at successively
smaller arguments. For instance the same transverse probability density
in each test gives the squared modulus of its Fourier transform. Only the
values at finite width are used in the locality hypothesis. We derive
the limit on the full four-dimensional measure.
-/
namespace FromAxioms.SpacetimeFields
open MeasureTheory Filter Topology LorentzSpectrum SpectralBoost SpacelikeSmearing
  InteractingStatistics SpectralFields
noncomputable section

structure Profile where
  w : Mom → ℂ
  continuous : Continuous w
  bound : ∀ p, ‖w p‖ ≤ 1
  normalized : w 0 = 1

def Profile.scale (W : Profile) (k : ℕ) (p : Four) := W.w ((1/((k:ℝ)+1)) • p.2)

def Profile.reverse (W : Profile) : Profile where
  w := fun p => starRingEnd ℂ (W.w p)
  continuous := Complex.continuous_conj.comp W.continuous
  bound := fun p => by simpa using W.bound p
  normalized := by simp [W.normalized]

theorem narrow (W : Profile) (p : Four) :
    Tendsto (fun k => W.scale k p) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const p.2
  rw [zero_smul] at h
  simpa only [W.normalized,Function.comp_def,Profile.scale] using (W.continuous.tendsto 0).comp h

variable {a b : ℕ}

theorem limit (D : Data a b) (J : Test) (W : Profile) {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun k => ∫ p, W.scale k p * transform J s 0 (axis a b p) ∂D.μ)
      atTop (𝓝 (reading J (projected D) s 0)) := by
  have hm : Continuous (Function.uncurry (wave s 0)) := by
    unfold Function.uncurry wave
    fun_prop
  have ht : AEStronglyMeasurable (transform J s 0) (Measure.map (axis a b) D.μ) :=
    (hm.aestronglyMeasurable (μ := (projected D).μ.prod J.σ)).integral_prod_right'
  rw [reading,show (projected D).μ = Measure.map (axis a b) D.μ from rfl,integral_map (measurable_axis a b).aemeasurable ht]
  obtain ⟨d,hd⟩ := D.growth
  obtain ⟨C,hc⟩ := rapid J d
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hd.const_mul C) ?_
  · refine Eventually.of_forall fun k => ?_
    have hw : Continuous (W.scale k) := W.continuous.comp (by fun_prop)
    exact hw.aestronglyMeasurable.mul (ht.comp_measurable (measurable_axis a b))
  · refine Eventually.of_forall fun k => ?_
    filter_upwards [D.support] with p hp
    have cone : 0 ≤ (axis a b p).1 ∧ 0 ≤ (axis a b p).2 := by
      unfold axis
      split_ifs
      · exact ⟨hp.1,hp.2.1⟩
      · exact ⟨hp.2.1,hp.1⟩
    have he : energy (axis a b p) = energy p.1 := by
      unfold energy axis
      split_ifs <;> simp [add_comm]
    have hu := hc s 0 hs le_rfl _ cone
    rw [he] at hu
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.bound _)).trans hu
  · exact ae_of_all _ fun p => by
      simpa only [one_mul] using (narrow W p).mul_const (transform J s 0 (axis a b p))

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] {n : ℕ} (φ : InteractingStatistics.Field ι F H n)

structure Tests (i : ι) where
  f : ℕ → F
  g : ℕ → F
  real_f : ∀ k, φ.conj (f k) = f k
  real_g : ∀ k, φ.conj (g k) = g k
  separated : ∀ k, φ.sep (f k) (g k)
  J : Test
  W : Profile
  spectrum : ∀ k p, inner ℂ (φ.fourier (f k) p) (φ.fourier (g k) p) =
    W.scale k p * transform J 1 0 (axis (φ.up i) (φ.down i) p)

variable (L : LinearTests φ)

include L in
private theorem correlation (i : ι) (f g : ℕ → F) (J : Test) (W : Profile)
    (D : Data a b) (hμ : D.μ = (φ.S i).μ) {s : ℝ} (hs : |s| = 1)
    (h : ∀ k p, inner ℂ (φ.fourier (f k) p) (φ.fourier (g k) p) =
      W.scale k p * transform J s 0 (axis a b p)) :
    Tendsto (fun k => inner ℂ (φ.X i (f k) φ.Ω) (φ.X i (g k) φ.Ω))
      atTop (𝓝 (reading J (projected D) s 0)) := by
  apply (limit D J W hs).congr'
  refine Eventually.of_forall fun k => ?_
  have hp := polarization (L.states i) L.fourier (φ.S i).μ
    (by simpa only [L.transform] using L.finite i)
    (by simpa only [L.transform,L.state] using φ.norm i) (f k) (g k)
  simpa only [L.state,L.transform,h,hμ] using hp.symm

include L in
theorem sign (involution : ∀ i, φ.adj (φ.adj i) = i)
    (upper : ∀ i, φ.up (φ.adj i) = φ.up i) (lower : ∀ i, φ.down (φ.adj i) = φ.down i)
    {z : ℂ} (hl : localAt φ.X φ.sep z) (i : ι) (v : F) (hv : φ.X i v ≠ 0)
    (P : Tests φ i) : z = (-1)^n := by
  let T : Data (φ.up i) (φ.down i) :=
    ⟨(φ.S (φ.adj i)).μ,(φ.S (φ.adj i)).support,(φ.S (φ.adj i)).growth,
      by simpa only [upper,lower] using (φ.S (φ.adj i)).real_boost⟩
  have h₁ := correlation φ L i P.f P.g P.J P.W (φ.S i) rfl
    (s := 1) (by simp) P.spectrum
  have h₂ := correlation φ L (φ.adj i) P.g P.f P.J P.W.reverse T rfl
      (s := -1) (by simp) (by
    intro k p
    rw [← inner_conj_symm,P.spectrum,map_mul,transform,transform,← integral_conj]
    apply congrArg (fun z => starRingEnd ℂ (P.W.scale k p) * z)
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [wave,← Complex.exp_conj,map_sub,map_mul,map_add,map_neg,
      Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    congr 1
    ring)
  have he (j k : ι) (f g : F) (h : φ.sep f g) (hf : φ.conj f = f) (hg : φ.conj g = g) :
      inner ℂ (φ.X (φ.adj j) f φ.Ω) (φ.X k g φ.Ω) =
        z * inner ℂ (φ.X (φ.adj k) g φ.Ω) (φ.X j f φ.Ω) := by
    have hx := congrArg (fun A : Module.End ℂ H => inner ℂ φ.Ω (A φ.Ω)) (hl j k f g h)
    simpa only [Module.End.mul_apply,LinearMap.smul_apply,inner_smul_right,
      φ.adjoint,hf,hg] using hx
  have hz := SpacelikeBoundary.exchange P.J (φ.S i) T (signal φ hl i v hv) z
    (tendsto_nhds_unique h₁ ((h₂.const_mul z).congr' (Eventually.of_forall fun k => by
      simpa only [involution] using (he (φ.adj i) i _ _ (P.separated k)
        (P.real_f k) (P.real_g k)).symm)))
    (tendsto_nhds_unique h₂ ((h₁.const_mul z).congr' (Eventually.of_forall fun k => by
      simpa only [involution] using (he i (φ.adj i) _ _ (φ.symm _ _ (P.separated k))
        (P.real_g k) (P.real_f k)).symm)))
  obtain ⟨r,hr⟩ := φ.rank i
  rwa [hr,pow_add,pow_mul,neg_one_sq,one_pow,mul_one] at hz

include L in
theorem general_spin_statistics (involution : ∀ i, φ.adj (φ.adj i) = i)
    (upper : ∀ i, φ.up (φ.adj i) = φ.up i) (lower : ∀ i, φ.down (φ.adj i) = φ.down i)
    (active : ∃ i v, φ.X i v ≠ 0 ∧ Nonempty (Tests φ i))
    (locality : ∃ z, localAt φ.X φ.sep z) (i j : ι) (f g : F) (sep : φ.sep f g) :
    (Even n → φ.X i f * φ.X j g = φ.X j g * φ.X i f) ∧
    (Odd n → φ.X i f * φ.X j g = -(φ.X j g * φ.X i f)) := by
  obtain ⟨i₀,v,hv,⟨P⟩⟩ := active
  obtain ⟨z,hz⟩ := locality
  have h := hz i j f g sep
  rw [sign φ L involution upper lower hz i₀ v hv P] at h
  exact ⟨fun he => by simpa only [he.neg_one_pow,one_smul] using h,
    fun ho => by simpa only [ho.neg_one_pow,neg_one_smul] using h⟩

end
end FromAxioms.SpacetimeFields
