import math.BasisPinching
import math.ScaledEntropy
import math.Entanglement

/-!
# Two-basis entropic uncertainty with quantum memory

Use nats throughout. The output is diagonal in the measured basis, with
one block on B per outcome. Both the inequality and the saturation theorem
hold for arbitrary finite memory dimension.
-/
namespace Theory.BasisPinching
open Matrix Universal Measurement QuantumChannels Composite Shannon RelativeEntropy Real
open scoped Kronecker ComplexOrder
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (X Z : unitaryGroup A ℂ) {ρ : Matrix (A × B) (A × B) ℂ}

def conditional (ρ : Matrix (A × B) (A × B) ℂ) :=
  vonNeumann 1 ρ - vonNeumann 1 (ptraceA ρ)

def outcome (X : unitaryGroup A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :=
  conditional (dephase X ρ)

theorem uncertainty_of_bound (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {c : ℝ} (hc : 0 < c) (bound : ∀ i j, overlap X Z i j ≤ c) :
    -log c + conditional ρ ≤ outcome X ρ + outcome Z ρ := by
  have px : (dephase X ρ).PosSemidef := evolve_pos _ hp
  have pz : (dephase Z ρ).PosSemidef := evolve_pos _ hp
  have tz : (dephase Z ρ).trace = 1 := (Pinching.trace (lifted Z) ρ).trans ht
  have d : (↑(vonNeumann 1 (ptraceA (dephase Z ρ)) - vonNeumann 1 (dephase Z ρ) - log c) :
      EReal) ≤ ↑(vonNeumann 1 (dephase X ρ) - vonNeumann 1 ρ) := by
    calc
      _ ≤ relativeEntropy (dephase Z ρ) ((1 : Matrix A A ℂ) ⊗ₖ (c • ptraceA ρ)) := by
        simpa only [marginal] using ScaledEntropy.conditional_lower pz tz hc
      _ ≤ relativeEntropy (dephase Z ρ) (dephase Z (dephase X ρ)) :=
        antitone_right pz (evolve_pos _ px)
          (PosSemidef.one.kronecker ((ptraceA_posSemidef hp).smul hc.le))
          (upper X Z ρ bound hp)
      _ ≤ relativeEntropy ρ (dephase X ρ) :=
        kraus_data_processing (lifted Z).normalized hp px
      _ = _ := Pinching.relative (lifted X) hp
  rw [EReal.coe_le_coe_iff,marginal] at d
  simp only [outcome,conditional,marginal]
  linarith

/-- The overlap constant is the maximum squared inner product of columns. -/
theorem uncertainty [Nonempty A] (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    -log (maximum X Z) + conditional ρ ≤ outcome X ρ + outcome Z ρ :=
  uncertainty_of_bound X Z hp ht (maximum_pos X Z) (le_maximum X Z)

omit [DecidableEq A] in
theorem pure_sandwich (ψ : A → ℂ) (M : Matrix A A ℂ) :
    ketbra ψ ψ * M * ketbra ψ ψ = (ketbra ψ ψ * M).trace • ketbra ψ ψ := by
  rw [ketbra,vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,vecMulVec_smul,
    dotProduct_comm]

/-- A pinched pure input with equiprobable outcomes is proportional to a projection. -/
theorem equiprobable {I : Type*} [Fintype I] {P : I → Matrix A A ℂ} (h : Projective P)
    {ψ : A → ℂ} (ht : (ketbra ψ ψ).trace = 1) {r : ℝ}
    (hw : ∀ i, (ketbra ψ ψ * P i).trace = ↑r) :
    vonNeumann 1 (evolve P (ketbra ψ ψ)) = -log r := by
  apply ScaledEntropy.flat (evolve_pos _ (ketbra_posSemidef _))
    ((Pinching.trace h _).trans ht)
  let M := ketbra ψ ψ
  change (∑ i, P i * M * (P i)ᴴ) * evolve P M = r • ∑ i, P i * M * (P i)ᴴ
  rw [Matrix.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.hermitian i).eq,Matrix.mul_assoc,Pinching.block h,
    show P i * M * (P i * M * P i) = P i * (M * P i * M) * P i by
      simp only [Matrix.mul_assoc]]
  unfold M
  rw [pure_sandwich,hw,Matrix.mul_smul,Matrix.smul_mul]
  ext a b
  simp [Complex.real_smul]

variable {ψ : A × B → ℂ}

theorem maximal_memory (ht : (ketbra ψ ψ).trace = 1) {r : ℝ}
    (hm : ptraceB (ketbra ψ ψ) = r • (1 : Matrix A A ℂ)) :
    vonNeumann 1 (ptraceA (ketbra ψ ψ)) = -log r := by
  rw [← Entanglement.pure_reduced_entropy]
  apply ScaledEntropy.flat (ptraceB_posSemidef (ketbra_posSemidef ψ)) (by rwa [ptraceB_trace])
  rw [hm,Matrix.smul_mul,Matrix.one_mul]

theorem perfect_prediction (ht : (ketbra ψ ψ).trace = 1) {r : ℝ}
    (hm : ptraceB (ketbra ψ ψ) = r • (1 : Matrix A A ℂ)) :
    outcome X (ketbra ψ ψ) = 0 := by
  rw [outcome,conditional,marginal,maximal_memory ht hm,sub_eq_zero]
  refine equiprobable (lifted X) ht fun i => ?_
  rw [liftA,reduced_state_alice,hm,Matrix.smul_mul,Matrix.one_mul,trace_smul,tr_atom,
    Complex.real_smul,mul_one]

/-- With mutually unbiased bases and maximal entanglement, each outcome
entropy conditioned on B and the lower bound all vanish. -/
theorem sharp [Nonempty A] (ht : (ketbra ψ ψ).trace = 1)
    (hm : ptraceB (ketbra ψ ψ) = (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ))
    (hu : ∀ i j, overlap X Z i j = (Fintype.card A : ℝ)⁻¹) :
    outcome X (ketbra ψ ψ) = 0 ∧ outcome Z (ketbra ψ ψ) = 0 ∧
      -log (maximum X Z) + conditional (ketbra ψ ψ) = 0 := by
  refine ⟨perfect_prediction X ht hm,perfect_prediction Z ht hm,?_⟩
  have hc : maximum X Z = (Fintype.card A : ℝ)⁻¹ := by
    obtain ⟨i⟩ := ‹Nonempty A›
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => (hu _ _).le) ?_
    exact (hu i i).symm.le.trans (le_maximum X Z i i)
  have pure : vonNeumann 1 (ketbra ψ ψ) = 0 := by
    have t := ht
    rw [ketbra_trace] at t
    have q : ketbra ψ ψ * ketbra ψ ψ = (1 : ℝ) • ketbra ψ ψ := by
      rw [ketbra_mul_ketbra,t,one_smul,one_smul]
    simpa using ScaledEntropy.flat (ketbra_posSemidef ψ) ht q
  rw [hc,conditional,pure,maximal_memory ht hm]
  ring

end
end Theory.BasisPinching
