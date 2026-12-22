import physics.CHSHCertification

/-!
# Errors for both outcomes of each binary test
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v u : H} {ε : ℝ}

def outcome (T : H →ₗᵢ[ℂ] H) (b : Bool) (x : H) : H :=
  if b then half • (x + T x) else half • (x - T x)

theorem projector {T : H →ₗᵢ[ℂ] H} (ht : ∀ x, T (T x) = x) (b : Bool) (x : H) :
    outcome T b (outcome T b x) = outcome T b x := by
  cases b <;> simp [outcome,ht,half] <;> module

theorem outcome_estimate (T : H →ₗᵢ[ℂ] H) (S : Bits H →ₗᵢ[ℂ] Bits H) (b : Bool)
    (h : ‖extract A B v - singlet u‖ ≤ ε) (h' : ‖extract A B (T v) - S (singlet u)‖ ≤ ε) :
    ‖extract A B (outcome T b v) - outcome S b (singlet u)‖ ≤ ε := by
  cases b
  · have e : extract A B (outcome T false v) - outcome S false (singlet u) =
        half • ((extract A B v - singlet u) - (extract A B (T v) - S (singlet u))) := by
      simp [outcome]; module
    rw [e,norm_smul,half_norm]
    linarith only [h,h',norm_sub_le (extract A B v - singlet u) (extract A B (T v) - S (singlet u))]
  · have e : extract A B (outcome T true v) - outcome S true (singlet u) =
        half • ((extract A B v - singlet u) + (extract A B (T v) - S (singlet u))) := by
      simp [outcome]; module
    rw [e,norm_smul,half_norm]
    linarith only [h,h',norm_add_le (extract A B v - singlet u) (extract A B (T v) - S (singlet u))]

theorem Certified.outcomes (h : Certified A B v u ε) (b : Bool) :
    ‖extract A B (outcome A.Z b v) - outcome left.Z b (singlet u)‖ ≤ ε ∧
    ‖extract A B (outcome A.X b v) - outcome left.X b (singlet u)‖ ≤ ε ∧
    ‖extract A B (outcome B.Z b v) - outcome right.Z b (singlet u)‖ ≤ ε ∧
    ‖extract A B (outcome B.X b v) - outcome right.X b (singlet u)‖ ≤ ε :=
  ⟨outcome_estimate _ _ b h.state h.az, outcome_estimate _ _ b h.state h.ax,
   outcome_estimate _ _ b h.state h.bz, outcome_estimate _ _ b h.state h.bx⟩


end
end Theory.Rigidity
