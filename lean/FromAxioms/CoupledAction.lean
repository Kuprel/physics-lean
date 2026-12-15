import FromAxioms.MaxwellAction
import FromAxioms.QEDGauge

/-!
# Compatibility of the low-order terms

Use the *same* Maxwell density when varying the metric and the potential.
Replacing the matter current with the Dirac current preserves the local
gauge symmetry. A separate non-Abelian calculation verifies consistency
of the cubic field-strength terms from closure of the charge algebra.
-/
namespace FromAxioms.CoupledAction
open Matrix Curvature FirstOrderAction PalatiniVariation MaxwellAction
noncomputable section
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A) (g gi : Mat n A) (s : A)

theorem scaled_pair (t : ℝ) (B X : Mat n A) : pair B (t • X) = t • pair B X := by
  simp only [pair,Matrix.smul_apply,mul_smul_comm,Finset.smul_sum]

def metricEM (B F : Mat n A) := (-1/4 : ℝ) •
  (s * (2 * pair B (F * gi * Fᵀ)) - (1/2 : ℝ) • (s * pair B g) * Maxwell.invariant gi F)

theorem combine (P : Conn n A) (B F T : Mat n A) (Λ : A) (κ : ℝ) :
    first δ Γ P g gi s B Λ κ T + (2 * κ) • metricEM g gi s B F =
      first δ Γ P g gi s B Λ κ (T + Maxwell.stress g gi F) := by
  rw [metricEM,metric_stress,smul_smul,show 2 * κ * (-1/2) = -κ by ring,
    neg_smul,← mul_smul_comm,← scaled_pair]
  simp only [first,smul_add,pair_sub,pair_add,mul_sub,mul_add]
  abel

theorem coupled_iff (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1) (ht : TorsionFree Γ)
    (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s)
    (Λ : A) (κ : ℝ) (F T : Mat n A) (hT : Tᵀ = T) :
    (∀ B : Mat n A, Bᵀ = B → ∃ P : Conn n A,
      first δ Γ P g gi s B Λ κ T + (2 * κ) • metricEM g gi s B F =
        boundary δ P (s • gi)) ↔
    einstein δ Γ g gi + Λ • g = κ • (T + Maxwell.stress g gi F) := by
  simp_rw [combine]
  exact equation δ Γ g gi s hδ hg hi ht hc hs hv Λ κ _
    (by rw [transpose_add,hT,Maxwell.stress_symm g gi hg hi])

def PotentialLaw (P J : Fin n → A) :=
  ∀ Z, density δ gi s (P+Z) - density δ gi s P - density δ gi s Z =
    source gi s J Z - flux δ gi s (Maxwell.fieldStrength δ P) Z

theorem current_conserved (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (ht : TorsionFree Γ) (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s)
    (P J : Fin n → A) (h : PotentialLaw δ gi s P J) : Maxwell.covDiv δ Γ gi J = 0 := by
  rw [← (maxwell_iff δ Γ g gi s ht hg hi hc hs hv P J).mp h]
  exact Maxwell.charge_conservation _ _ _ _ hδ ht hg hi hc _ (Maxwell.fieldStrength_antisymm δ P)

section Dirac
variable (d : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A) (C : A →+* A)

theorem flat_iff (P J : Fin 4 → A) :
    PotentialLaw d flat 1 P J ↔ Maxwell.current d 0 flat (Maxwell.fieldStrength d P) = J := by
  have hg : (flat : Mat 4 A)ᵀ = flat := by
    ext i j
    rw [Matrix.transpose_apply, flat_apply, flat_apply, Curvature.eta_comm]
  exact maxwell_iff d 0 flat flat 1 Maxwell.zero_torsion_free hg flat_mul_flat
    (Maxwell.zero_compatible_flat d) isUnit_one (fun i => by simp) P J

theorem dirac_gauge (hd : Commuting d) (e m : ℝ) (P ψ : Fin 4 → A)
    (χ u : A) (hu : QEDGauge.PhaseLaw d (ι (Complex.I * e)) χ u) (hc : C u * u = 1)
    (hψ : QEDGauge.dirac d ι (ι (Complex.I * e)) P ψ = -ι m • ψ)
    (h : PotentialLaw d flat 1 P (QEDGauge.source ι C (-e) ψ)) :
    QEDGauge.dirac d ι (ι (Complex.I * e)) (P + Maxwell.grad d χ) (u • ψ) = -ι m • (u • ψ) ∧
    PotentialLaw d flat 1 (P + Maxwell.grad d χ) (QEDGauge.source ι C (-e) (u • ψ)) := by
  rw [flat_iff] at h ⊢
  exact QEDGauge.maxwell_dirac_gauge d ι C hd e m P ψ χ u hu hc ⟨hψ,h⟩

end Dirac


section Gauge
variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℂ R]
    (T : ι → R) (f : ι → ι → ι → ℂ) (ind : LinearIndependent ℂ T)
    (closure : ∀ a b, T a * T b - T b * T a = ∑ c, f a b c • T c)

def adj (f : ι → ι → ι → ℂ) (a : ι) := Matrix.of fun i j => f a j i

include ind closure in
theorem adjoint_closure (a b : ι) :
    adj f a * adj f b - adj f b * adj f a = ∑ c, f a b c • adj f c := by
  obtain ⟨skew,jac⟩ := Forces.charges_form_lie_algebra T f ind closure
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,
    adj,Matrix.of_apply,smul_eq_mul]
  have hh := jac a b j i
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Eq.trans _ (congrArg Neg.neg hh |>.trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    rw [skew d a i,skew j a d,skew d b i]
    ring

def quadratic (f : ι → ι → ι → ℂ) (a b : ι) := (adj f a * adj f b).trace

include ind closure in
/-- Adjoint invariance of the contraction used in the gauge kinetic term. -/
theorem gauge_contraction (a b c : ι) :
    (∑ d, f a b d * quadratic f d c) + (∑ d, f a c d * quadratic f b d) = 0 := by
  have hh (x y : ι) := adjoint_closure T f ind closure x y
  have hz : ((adj f a * adj f b - adj f b * adj f a) * adj f c +
      adj f b * (adj f a * adj f c - adj f c * adj f a)).trace = 0 := by
    rw [show (adj f a * adj f b - adj f b * adj f a) * adj f c +
      adj f b * (adj f a * adj f c - adj f c * adj f a) =
        adj f a * (adj f b * adj f c) - (adj f b * adj f c) * adj f a by noncomm_ring,
        trace_sub,trace_mul_comm,sub_self]
  rw [hh,hh] at hz
  simpa only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_sum,trace_smul,smul_eq_mul,quadratic] using hz
end Gauge

end
end FromAxioms.CoupledAction

