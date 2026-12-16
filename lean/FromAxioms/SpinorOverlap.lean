import FromAxioms.SpinorPackets

/-!
# Spinor vacuum contractions

Contract an upper component with the corresponding lower component.
The off-diagonal Weyl block of the spin sum is ±m times the identity.
The azimuthal average then has no residual angular dependence.
-/
namespace FromAxioms.SpinorPackets
noncomputable section
open MeasureTheory Set SpectralBoost MassiveModes MassiveSpinors
open scoped ComplexConjugate InnerProductSpace

variable {m ε : ℝ}

def bra (f : H m) : Module.Dual ℂ (H m) :=
  ∑ s, (innerₛₗ ℂ (f s)).comp (LinearMap.proj s)

theorem bra_apply (f g : H m) : bra f g = ∑ s, ⟪f s, g s⟫_ℂ := by
  simp [bra]

theorem bra_integral (f g : H m) :
    bra f g = ∫ x, ∑ s, conj (f s x) * g s x ∂μ m := by
  have hi (s : Fin 2) : Integrable (fun x => conj (f s x) * g s x) (μ m) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (f s) (g s)
  rw [bra_apply, integral_finsetSum _ (fun s _ => hi s)]
  simp only [L2.inner_def, RCLike.inner_apply']

def first (b : Bool) (i : Fin 2) : Index := if b then .inr i else .inl i
def second (b : Bool) (i : Fin 2) : Index := if b then .inl i else .inr i

theorem coeff_inner (hm : 0 < m) {x : Point} (hx : x.1 ∈ region m) (b : Bool) (i : Fin 2) :
    ∑ s, conj (coeff m b (first b i) s x) * coeff m b (second b i) s x =
      if b then -(m:ℂ) else m := by
  obtain ⟨B,hB,e⟩ := represents hm hx
  have h := mixed hB i b
  rw [e] at h
  cases b
  · simpa [coeff,first,second] using h
  · simp only [coeff,first,second,if_true]
    simpa only [if_true,mul_comm] using h

theorem pointwise (hm : 0 < m) {x : Point} (hx : x.1 ∈ region m)
    (ε l r : ℝ) (b : Bool) (i : Fin 2) :
    ∑ s, conj (profile m ε l b (first b i) s x) * profile m ε r b (second b i) s x =
      (if b then -(m:ℂ) else m) * Complex.exp (-(ε:ℂ) * energy x.1 -
        Complex.I*(l-r : ℝ)*((x.1.1:ℂ)-x.1.2)) := by
  rw [← coeff_inner hm hx b i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [profile,profile,map_mul,mul_mul_mul_comm,ScalarField.overlap,
    VacuumModes.wave,← Complex.exp_add]
  congr 2
  unfold energy
  push_cast
  linear_combination ((ε:ℂ)*x.1.1 + ε*x.1.2) * Complex.I_sq

theorem azimuth (m : ℝ) (f : Mom → ℂ) :
    (∫ x, f x.1 ∂μ m) = ∫ p, f p ∂(spectrum m).μ := by
  rw [integral_fun_fst]
  have h : angleMeasure.real univ = 1 := by
    simp [angleMeasure, Measure.real,Real.volume_Ioo]
  rw [h, one_smul]
  rfl

theorem overlap (hm : 0 < m) (he : 0 < ε) (l r : ℝ) (b : Bool) (i : Fin 2) :
    bra (packet hm he l b (first b i)) (packet hm he r b (second b i)) =
      (if b then -(m:ℂ) else m) * LocalSpin.W (spectrum m) ε (l-r) := by
  have h (d : ℝ) (j : Index) : ∀ᵐ x ∂μ m, ∀ s, packet hm he d b j s x = profile m ε d b j s x :=
    ae_all_iff.mpr fun s => (square_integrable hm he d b j s).coeFn_toLp
  rw [bra_integral,LocalSpin.W,← integral_const_mul,← azimuth]
  apply integral_congr_ae
  filter_upwards [supported m, h l (first b i), h r (second b i)] with x hx h₁ h₂
  simp only [h₁,h₂]
  exact pointwise hm hx ε l r b i

end
end FromAxioms.SpinorPackets
