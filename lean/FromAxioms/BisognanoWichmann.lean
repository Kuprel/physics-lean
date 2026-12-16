import FromAxioms.WedgeDynamics
import FromAxioms.Unruh

/-!
# Bisognano–Wichmann and the Unruh temperature

A modular parameter t boosts the right wedge by rapidity −2πt.
The positive strip for proper time therefore has width 2πc/a.
The state and its algebra are the cyclic scalar Weyl vacuum and its
double commutant. The proof works for every scalar spectrum in
`WedgeCorrelation.Spectrum`, including its fixed-mass specialization.
-/

namespace FromAxioms.BisognanoWichmann
noncomputable section
open WedgeWave WedgeTest WedgeBoost WedgeCorrelation WeylVacuum WedgeGroup WedgeDynamics
  ModularStrip ImaginaryTime Horizon Complex
open scoped Real InnerProductSpace

def observer (c a τ : ℝ) : X :=
  ((obsX c a τ + c * obsT c a τ,obsX c a τ - c * obsT c a τ),0)

theorem trajectory (c a τ : ℝ) :
    observer c a τ = boost (a*τ/c) (observer c a 0) := by
  simp only [observer,obsX,obsT,Real.cosh_eq,Real.sinh_eq,boost,mul_zero,zero_div,neg_zero,
    Real.exp_zero]
  congr 2 <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : Spectrum} (V : Vacuum S E)

theorem bisognano_wichmann :
    (∀ x w, VacuumAlgebra.modular V.Ω (algebra V) x w ↔ Imaginary (U V) x w) ∧
    (∀ t f, evolve V t (V.W f) = V.W (act (-2*π*t) f)) ∧
    (∀ t A, A ∈ algebra V → evolve V t A ∈ algebra V) :=
  ⟨modular_boost V,geometric V,fun t _ => preserves V t⟩

def proper (c a τ : ℝ) := evolve V (-(a*τ/c)/(2*π))

theorem proper_boost (c a τ : ℝ) (f : Test) :
    proper V c a τ (V.W f) = V.W (act (a*τ/c) f) := by
  rw [proper,geometric,rapidity]
  have hp := Real.pi_ne_zero
  congr 2
  field_simp

/-- KMS in physical units. The map z ↦ iβz sends the vertical unit
strip to 0 ≤ Im τ ≤ β. The two edge identities use actual clock time. -/
def Thermal (c a β : ℝ) : Prop :=
  0 < β ∧ ∀ A B : E →L[ℂ] E, A ∈ algebra V → B ∈ algebra V →
    ∃ F : ℂ → ℂ, Regular (fun z => F (I * β * z)) ∧
      ∀ τ : ℝ, F τ = expect V (A * proper V c a τ B) ∧
        F (τ + I * β) = expect V (proper V c a τ B * A)

theorem all_observables {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Thermal V c a (2*π*c/a) := by
  let β := 2*π*c/a
  have hβ : 0 < β := by unfold β; positivity
  refine ⟨hβ,fun A B ha' hb' => ?_⟩
  obtain ⟨F,h,l,r⟩ := kms V ha' hb'
  have hn : I * (β:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hβ.ne')
  refine ⟨fun z => F (z/(I*β)),?_,fun τ => ?_⟩
  · change Regular (fun z => F (I*β*z/(I*β)))
    simp only [mul_div_cancel_left₀ _ hn]
    exact h
  have e : (τ:ℂ)/(I*β) = edge (-(a*τ/c)/(2*π)) := by
    rw [div_eq_iff hn,edge]
    unfold β
    push_cast
    rw [mul_assoc _ I,← mul_assoc I,I_mul_I]
    field_simp [ofReal_ne_zero.mpr ha.ne', ofReal_ne_zero.mpr hc.ne',ofReal_ne_zero.mpr Real.pi_ne_zero]
  constructor
  · change F (τ/(I*β)) = _
    rw [e]
    exact l _
  change F ((τ + I*β)/(I*β)) = _
  rw [add_div,div_self hn,e,add_comm]
  exact r _

theorem temperature {c a ℏ k : ℝ} (hc : 0 < c) (ha : 0 < a) (hh : 0 < ℏ) (hk : 0 < k) :
    let T := ℏ*a/(2*π*c*k)
    0 < T ∧ Thermal V c a (ℏ/(k*T)) := by
  dsimp
  refine ⟨by positivity,?_⟩
  rw [show ℏ/(k*(ℏ*a/(2*π*c*k))) = 2*π*c/a by field_simp]
  exact all_observables V hc ha

end
end FromAxioms.BisognanoWichmann
