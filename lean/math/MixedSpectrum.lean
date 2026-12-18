import math.IsolatedMass
import math.MomentumProjection

/-! # Current matrix elements in the cyclic spectrum of an order parameter -/
namespace Theory.MixedSpectrum
open MeasureTheory SpectralCharacters Filter Topology TranslationSpectrum
open IsolatedMass (Event)
open scoped InnerProductSpace
noncomputable section

abbrev Parameter := StrongDual ℝ Event
def coord (i : Fin 4) : Parameter := ContinuousLinearMap.proj i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : Data Event H) (x : H)

/-- The adjoint takes the component in the cyclic space of x. No
multiplicity-one assumption on the translations is required. -/
def channel : H →L[ℂ] Lp ℂ 2 (D.μ x) :=
  ContinuousLinearMap.adjoint (D.cyclic x).choose.toContinuousLinearMap

theorem matrix_element (L : Parameter) (v : H) :
    ⟪vec (D.μ x) L,channel D x v⟫_ℂ = ⟪D.T L x,v⟫_ℂ := by
  rw [channel,ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun y => ⟪y,v⟫_ℂ) ((D.cyclic x).choose_spec.1 L)

theorem intertwines (L : Parameter) (v : H) :
    channel D x (D.T L v) = rotate L (channel D x v) := by
  apply sub_eq_zero.mp
  apply SpectralCharacters.total (μ := D.μ x)
  intro K
  rw [inner_sub_right,matrix_element,
    ← (D.T (-L)).inner_map_map,← D.add,← D.add,neg_add_cancel,D.zero,
    ← (rotate (-L)).inner_map_map,rotate_vec]
  have h : rotate (-L) (rotate L (channel D x v)) = channel D x v := by
    apply Lp.ext
    filter_upwards [rotate_ae (-L) (rotate L (channel D x v)),
      rotate_ae L (channel D x v)] with p hp hq
    simp [hp,hq,e,← mul_assoc,← Complex.exp_add]
  rw [h,matrix_element,sub_self]

variable {μ : Measure Event}

/-- Pass a strong derivative in L² to the spectral multiplier by taking
an almost everywhere convergent subsequence of the difference quotients. -/
theorem multiplier (L : Parameter) (v y : Lp ℂ 2 μ)
    (hd : HasDerivAt (fun t : ℝ => rotate (t • L) v) y 0) :
    ∀ᵐ p ∂μ, y p = Complex.I * (L p : ℂ) * v p := by
  let q (t : ℝ) := slope (fun s : ℝ => rotate (s • L) v) 0 t
  let g (p : Event) (s : ℝ) := e (s • L) p * v p
  have eq (t : ℝ) : ∀ᵐ p ∂μ, q t p = slope (g p) 0 t := by
    simp only [q,g,slope_def_module]
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (rotate (t • L) v - rotate ((0:ℝ) • L) v),
      Lp.coeFn_sub (rotate (t • L) v) (rotate ((0:ℝ) • L) v),rotate_ae (t • L) v,
      rotate_ae ((0:ℝ) • L) v] with p a b c d
    rw [a,Pi.smul_apply,b,Pi.sub_apply,c,d]
  have diff (p : Event) : HasDerivAt (g p) (Complex.I * (L p : ℂ) * v p) 0 := by
    simpa [g,e,mul_comm (L p : ℂ) Complex.I] using
      (((((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (L p : ℂ)).mul_const
        Complex.I).cexp).mul_const (v p))
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 y) := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  filter_upwards [h,ae_all_iff.mpr (fun i => eq (s i))] with p hp hq
  apply tendsto_nhds_unique hp
  exact ((hasDerivAt_iff_tendsto_slope.mp (diff p)).comp hs).congr'
    (Eventually.of_forall fun i => (hq i).symm)

theorem translation (i : Fin 4) {v y : H}
    (h : HasDerivAt (fun t : ℝ => D.T (t • coord i) v) y 0) :
    ∀ᵐ p ∂D.μ x, channel D x y p = Complex.I * (p i : ℂ) * channel D x v p := by
  have k := (channel D x).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t : ℝ => channel D x (D.T (t • coord i) v))
    (channel D x y) 0 at k
  simp_rw [intertwines] at k
  exact multiplier (coord i) _ _ k

end
end Theory.MixedSpectrum
