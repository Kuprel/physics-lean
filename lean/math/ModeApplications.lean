import math.ModeReadings

/-! # Measured mode signs and repeated labels -/
namespace Theory.ModeApplications
noncomputable section
open SpinStatistics PremiseLinks FieldLocality PulseCausality ModeReadings

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {R : Experiment Frame Site Link} {K : Controls Site G} {Ω : H}
  {κ l : ℂ} {ζ : ℝ}

/-- Sum over all assignments, weighting odd permutations by the
measured exchange multiplier. Overall normalization is immaterial. -/
def amplitude {α : Type*} {N : ℕ} (ζ : ℝ) (φ : (Fin N → α) → ℂ) (x : Fin N → α) :=
  ∑ σ : Equiv.Perm (Fin N), (if σ.sign = 1 then 1 else -(ζ : ℂ)) * φ (x ∘ σ)

/-- Reindexing by a transposition proves the swap law for this construction. -/
theorem swap {α : Type*} {N : ℕ} (hz : ζ = 1 ∨ ζ = -1) (φ : (Fin N → α) → ℂ)
    (x : Fin N → α) (a b : Fin N) (hne : a ≠ b) :
    amplitude ζ φ (x ∘ Equiv.swap a b) = -(ζ : ℂ) * amplitude ζ φ x := by
  unfold amplitude
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b : Equiv.Perm (Fin N))) _ _ ?_
  intro σ
  change _ = -(ζ : ℂ) * ((if (Equiv.swap a b * σ).sign = 1 then 1 else -(ζ : ℂ)) *
    φ ((x ∘ Equiv.swap a b) ∘ σ))
  rw [map_mul,Equiv.Perm.sign_swap hne]
  rcases Int.units_eq_one_or σ.sign with e|e <;> rcases hz with rfl|rfl <;> simp [e]
end
end Theory.ModeApplications
