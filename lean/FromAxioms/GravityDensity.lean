import FromAxioms.MetricGaugeTerm

/-!
# Leading metric contractions and the coupled field equations

For one Riemann tensor choose arbitrary weights for the three partitions
of its four slots into metric pairs. The reduction holds off shell, even
with an independent connection. The simultaneous metric and potential
variations use the explicit boundary terms of the reduced densities.
-/
namespace FromAxioms.GravityDensity
open Matrix Curvature FirstOrderAction PalatiniVariation CoupledAction
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A) (g gi : Mat n A) (s : A)

def parallelTrace :=
  ∑ a, ∑ d, gi a d * pair gi (g * curvature δ Γ a d)

def crossed :=
  ∑ b, ∑ d, gi b d * ∑ a, ∑ e, gi a e * (g * curvature δ Γ a d) e b

def reversed :=
  ∑ b, ∑ d, gi b d * ∑ a, ∑ e, gi a e * (g * curvature δ Γ d a) e b

def contractions (x y z : A) :=
  x * parallelTrace δ Γ g gi + y * crossed δ Γ g gi + z * reversed δ Γ g gi

theorem reduce (hg : gᵀ = g) (hi : g * gi = 1) (x y z : A) :
    contractions δ Γ g gi x y z = (y-z) * Curvature.scalar δ Γ gi := by
  have h₁ : parallelTrace δ Γ g gi = 0 := by
    apply Maxwell.sum_antisymm_eq_zero
    intro a d
    rw [Maxwell.entry_symm (inverse_symm g gi hg hi) a d,curvature_antisymm δ Γ a d]
    simp only [pair,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have h₂ : crossed δ Γ g gi = Curvature.scalar δ Γ gi := by
    unfold crossed Curvature.scalar
    simp_rw [ricci_eq_sum_lowered δ Γ g gi hi]
  have h₃ : reversed δ Γ g gi = -crossed δ Γ g gi := by
    have he (a d : Fin n) : g * curvature δ Γ d a = -(g * curvature δ Γ a d) := by
      rw [curvature_antisymm δ Γ d a,Matrix.mul_neg]
    unfold reversed crossed
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [he a d]
    simp only [Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [contractions,h₁,h₃,h₂]
  ring

theorem density (hg : gᵀ = g) (hi : g * gi = 1) (x y z Λ : A) (hu : y-z = 1) :
    s * (contractions δ Γ g gi x y z - 2*Λ) =
    s * (Curvature.scalar δ Γ gi - 2*Λ) := by
  rw [reduce δ Γ g gi hg hi,hu,one_mul]

/-- After normalizing both kinetic terms, the joint variational test
gives Einstein with total stress, Maxwell and charge conservation. -/
theorem coupled (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (ht : TorsionFree Γ) (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s)
    (t a b c : A) (hu : b-c = 1) (Λ : A) (κ : ℝ) (T : Mat n A) (hT : Tᵀ = T)
    (P J : Fin n → A) :
    ((∀ B : Mat n A, Bᵀ = B → ∃ Q : Conn n A,
      first δ Γ Q g gi s B Λ κ T + (2 * κ) • metricEM g gi s B (Maxwell.fieldStrength δ P) =
        boundary δ Q (s • gi)) ∧ MetricGaugeTerm.stationary δ gi s t a b c P J) ↔
    einstein δ Γ g gi + Λ • g = κ • (T + Maxwell.stress g gi (Maxwell.fieldStrength δ P)) ∧
    Maxwell.current δ Γ gi (Maxwell.fieldStrength δ P) = J ∧ Maxwell.covDiv δ Γ gi J = 0 :=
  and_congr (coupled_iff δ Γ g gi s hδ hg hi ht hc hs hv Λ κ _ T hT)
    (MetricGaugeTerm.equations δ Γ g gi s t a b c hδ hg hi ht hc hs hv hu P J)

end
end FromAxioms.GravityDensity
