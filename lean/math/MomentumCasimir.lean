import math.PoincareMomentum

/-!
# The quadratic Casimir on a smooth irreducible family

The spectral shell result gives one mass for the entire representation.
Apply the strong derivative to each translation channel twice. This
identifies the quadratic operator on the common domain, without using
generalized momentum eigenvectors or bounded-generator assumptions.
-/
namespace Theory.PoincareDomain
open SharpMass MixedSpectrum MeasureTheory Filter
open scoped InnerProductSpace Matrix.Norms.Operator
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Action H} (h : Eligible U)

def square (U : Action H) (i : Fin 4) (x : H) := momentum U i (momentum U i x)

def casimir (U : Action H) (x : H) :=
  square U 0 x - square U 1 x - square U 2 x - square U 3 x

theorem multiplier {x : H} (hx : x ∈ domain U) (z : H) (i : Fin 4) :
    ∀ᵐ p ∂(data h).μ z, channel (data h) z (momentum U i x) p =
      (p i : ℂ) * channel (data h) z x p := by
  let F := channel (data h) z
  let y := d U (shift (disp (coord i))) x
  have he := MixedSpectrum.translation (data h) z i (v := x) (y := y) (rate hx (coord i))
  rw [momentum,observable,map_smul]
  filter_upwards [he,Lp.coeFn_smul (-Complex.I) (F y)] with p hp ha
  change (-Complex.I • F y : Lp ℂ 2 _) p = _
  rw [ha,Pi.smul_apply,smul_eq_mul]
  change -Complex.I * channel (data h) z y p = _
  rw [hp, ← mul_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem square_multiplier {x : H} (hx : x ∈ domain U) (z : H) (i : Fin 4) :
    ∀ᵐ p ∂(data h).μ z, channel (data h) z (square U i x) p =
      ((p i : ℂ)^2) * channel (data h) z x p := by
  have hm : momentum U i x ∈ domain U := stable hx (coord i)
  filter_upwards [multiplier h hx z i, multiplier h hm z i] with p hp hq
  rw [square,hq,hp,sq,mul_assoc]

include h in
theorem sharp : ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ domain U, casimir U x = (m^2 : ℂ) • x := by
  obtain ⟨m,hm,hs⟩ := SharpMass.sharp_mass h
  refine ⟨m,hm,fun x hx => ?_⟩
  apply ext_inner_left ℂ
  intro z
  let D := data h
  let F := channel D z
  have he : F (casimir U x) = F ((m^2 : ℂ) • x) := by
    rw [casimir,map_sub,map_sub,map_sub,map_smul]
    let a := fun i => F (square U i x)
    apply Lp.ext
    filter_upwards [hs z,square_multiplier h hx z 0,square_multiplier h hx z 1,
      square_multiplier h hx z 2,square_multiplier h hx z 3,
      Lp.coeFn_sub (a 0 - a 1 - a 2) (a 3), Lp.coeFn_sub (a 0 - a 1) (a 2),
      Lp.coeFn_sub (a 0) (a 1), Lp.coeFn_smul (m^2 : ℂ) (F x)] with p hp h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change (a 0 - a 1 - a 2 - a 3) p = ((m^2 : ℂ) • F x : Lp ℂ 2 _) p
    rw [h₄,Pi.sub_apply,h₅,Pi.sub_apply,h₆,Pi.sub_apply,h₇,Pi.smul_apply,smul_eq_mul]
    have hq := congrArg Complex.ofReal hp.2
    simp only [Wigner.interval,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_pow] at hq
    unfold a F D
    rw [h₀,h₁,h₂,h₃]
    linear_combination -(channel (data h) z x p) * hq
  have hh := congrArg (inner ℂ (SpectralCharacters.vec (D.μ z) 0)) he
  simpa only [F, MixedSpectrum.matrix_element, D.zero] using hh

end
end Theory.PoincareDomain
