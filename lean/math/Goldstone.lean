import math.GoldstoneCurrent

/-!
# Goldstone mode for a broken continuous global symmetry

The cutoff charges need only generate the infinitesimal variation of
one observable in vacuum expectation. The charges themselves need not
converge as operators on the vacuum Hilbert space.
-/
namespace Theory.Goldstone
open MeasureTheory MixedSpectrum TranslationSpectrum MomentumProjection
open Filter Topology SpectralCharacters
open IsolatedMass (Event)
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : Data Event H) (x : H)

/-- Positive-energy zero-mass component of the scalar excitation. -/
def mode := (D.cyclic x).choose (cut (D.μ x) measurable_shell)

theorem spectrum : D.μ (mode D x) = (D.μ x).restrict shell := by
  rw [mode,(D.cyclic x).choose_spec.2.2,cut_distribution]

theorem projected : mode D x = P D measurable_shell x := by
  symm
  apply MomentumProjection.unique D measurable_shell
  · apply (D.null_iff _ _).mpr
    rw [spectrum,Measure.restrict_apply measurable_shell.compl,Set.compl_inter_self,measure_empty]
  · apply (D.null_iff _ _).mpr
    have h : x - mode D x = (D.cyclic x).choose (cut (D.μ x) measurable_shell.compl) := by
      rw [sub_eq_iff_eq_add,add_comm,mode,← map_add,split,(D.cyclic x).choose_spec.1,D.zero]
    rw [h,(D.cyclic x).choose_spec.2.2,cut_distribution,
      Measure.restrict_apply measurable_shell,Set.inter_compl_self,measure_empty]

/-- Conservation and Lorentz covariance remove the entire massive
component of the current-scalar matrix element, including any continuum. -/
theorem saturation {J : Fin 4 → H} (hp : ∀ᵐ p ∂D.μ x, 0 ≤ p 0)
    (hd : Conserved D J) (hl : ∀ᵐ p ∂D.μ x, Covariant p (current D x J p)) :
    ⟪mode D x,J 0⟫_ℂ = ⟪x,J 0⟫_ℂ := by
  have e : ⟪x,J 0⟫_ℂ = ⟪vec (D.μ x) 0,channel D x (J 0)⟫_ℂ := by
    rw [matrix_element,D.zero]
  have h : ⟪mode D x,J 0⟫_ℂ = ⟪cut (D.μ x) measurable_shell,channel D x (J 0)⟫_ℂ := by
    rw [channel,ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [e,h,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae (μ := D.μ x) measurable_shell,vec_ae (μ := D.μ x) 0,hp,hl,
    transverse D x hd] with p hc hv h0 hs ht
  by_cases hmem : p ∈ shell
  · simp [hc,hv,hmem,SpectralCharacters.e]
  have van : channel D x (J 0) p = 0 :=
    by_contra fun hn => hmem (null h0 hs ht hn)
  simp [van]

/-- φ(s) is the transformed self-adjoint order parameter applied to Ω.
J(R,0) is the cutoff charge applied to Ω. The imaginary part gives the
vacuum expectation of i[Q_R,φ]. -/
def Broken (Ω : H) (φ : ℝ → H) (J : ℕ → Fin 4 → H) : Prop :=
  ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun s => (⟪Ω,φ s⟫_ℂ).re) b 0 ∧
    Tendsto (fun R => 2 * (⟪φ 0,J R 0⟫_ℂ).im) atTop (𝓝 b)

theorem goldstone {Ω : H} {φ : ℝ → H} {J : ℕ → Fin 4 → H}
    (hb : Broken Ω φ J) (hp : ∀ᵐ p ∂D.μ (φ 0), 0 ≤ p 0)
    (hd : ∀ R, Conserved D (J R))
    (hl : ∀ R, ∀ᵐ p ∂D.μ (φ 0), Covariant p (current D (φ 0) (J R) p)) :
    let y := mode D (φ 0)
    y ≠ 0 ∧ D.μ y = (D.μ (φ 0)).restrict shell ∧
    0 < (IsolatedMass.masses (D.μ (φ 0))).real {0} ∧
    ∀ R, ⟪y,J R 0⟫_ℂ = ⟪φ 0,J R 0⟫_ℂ := by
  intro y
  have he (R) : ⟪y,J R 0⟫_ℂ = ⟪φ 0,J R 0⟫_ℂ :=
    saturation D _ hp (hd R) (hl R)
  have hy : y ≠ 0 := by
    intro hz
    obtain ⟨b,hb',_,ht⟩ := hb
    simp_rw [← he,hz,inner_zero_left,Complex.zero_im,mul_zero] at ht
    exact hb' (tendsto_nhds_unique ht tendsto_const_nhds)
  refine ⟨hy,spectrum D _,?_,he⟩
  have h : 0 < (D.μ (φ 0)).real shell := by
    rw [← sq_norm D measurable_shell,← projected]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [IsolatedMass.masses,Measure.real,Measure.map_apply IsolatedMass.measurable
    (measurableSet_singleton _)]
  exact h.trans_le (measureReal_mono (fun _ hmem => hmem.2))

omit [CompleteSpace H] in
/-- A change of gauge representative has zero tangent in every physical
one-point function. A separate nontrivial global action would be needed. -/
theorem gauge {K : Type*} [AddCommGroup K] [Module ℂ K] (π : K →ₗ[ℂ] H)
    (Ω : H) (φ : ℝ → K) (J : ℕ → Fin 4 → H)
    (h : ∀ t, φ t - φ 0 ∈ LinearMap.ker π) :
    ¬ Broken Ω (fun s => π (φ s)) J := by
  rintro ⟨b,hb,hd,_⟩
  have e (t) : π (φ t) = π (φ 0) := sub_eq_zero.mp
    (by rw [← map_sub]; exact h t)
  have f : (fun t => (⟪Ω,π (φ t)⟫_ℂ).re) = fun _ : ℝ => (⟪Ω,π (φ 0)⟫_ℂ).re :=
    funext fun t => by rw [e t]
  rw [f] at hd
  exact hb (hd.unique (hasDerivAt_const _ _))

end
end Theory.Goldstone
