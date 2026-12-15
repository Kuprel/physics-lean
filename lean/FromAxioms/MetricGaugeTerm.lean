import FromAxioms.CoupledAction

/-!
# Metric pairings of a gauge field

Allow the linear trace and all three pairings of the four indices of F⊗F.
This is the sector built with inverse metrics, without a volume tensor
or derivatives of F. The overall kinetic coefficient fixes the choice
of units for the potential. The first variation keeps the surface flux.
-/
namespace FromAxioms.MetricGaugeTerm
open Matrix Curvature Maxwell FirstOrderAction PalatiniVariation MaxwellAction
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

theorem trace_zero (gi F : Mat n A) (hs : giᵀ = gi) (ha : Fᵀ = -F) :
    pair gi F = 0 := by
  apply sum_antisymm_eq_zero
  intro i j
  rw [entry_symm hs i j,entry_antisymm ha i j,mul_neg]

def contractions (gi F : Mat n A) (t a b c : A) :=
  t * pair gi F + a * (pair gi F)^2 + b * pair F (gi*F*gi) + c * pair F (gi*Fᵀ*gi)

theorem reduce (gi F : Mat n A) (hs : giᵀ = gi) (ha : Fᵀ = -F) (t a b c : A) :
    contractions gi F t a b c = (b-c) * invariant gi F := by
  rw [contractions,trace_zero gi F hs ha,ha,Matrix.mul_neg,Matrix.neg_mul,
    contraction gi F hs]
  have hn (X : Mat n A) : pair F (-X) = -pair F X := by
    simp only [pair,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [hn]
  ring

variable (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A) (g gi : Mat n A) (s : A)
    (t a b c : A)

def lagrangian (P : Fin n → A) :=
  (-1/4 : ℝ) • (s * contractions gi (fieldStrength δ P) t a b c)

theorem normal (hs : giᵀ = gi) (hu : b-c = 1) :
    lagrangian δ gi s t a b c = density δ gi s := by
  funext P
  rw [lagrangian,reduce gi _ hs (fieldStrength_antisymm δ P),hu,one_mul,density]

def stationary (P J : Fin n → A) :=
  let L := lagrangian δ gi s t a b c
  ∀ Z, L (P+Z) - L P - L Z = source gi s J Z - flux δ gi s (fieldStrength δ P) Z

theorem equations (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (ht : TorsionFree Γ) (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s)
    (hu : b-c = 1) (P J : Fin n → A) :
    stationary δ gi s t a b c P J ↔
      Maxwell.current δ Γ gi (fieldStrength δ P) = J ∧ covDiv δ Γ gi J = 0 := by
  unfold stationary
  rw [normal δ gi s t a b c (inverse_symm g gi hg hi) hu]
  have iff := maxwell_iff δ Γ g gi s ht hg hi hc hs hv P J
  exact ⟨fun h => ⟨iff.mp h, CoupledAction.current_conserved δ Γ g gi s hδ hg hi ht hc hs hv P J h⟩,
    fun h => iff.mpr h.1⟩

end
end FromAxioms.MetricGaugeTerm
