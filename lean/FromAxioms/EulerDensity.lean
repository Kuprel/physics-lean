import FromAxioms.EulerContractions

/-!
# The four-dimensional Euler density and its boundary variation

The result concerns a local Lagrangian. It does not discard a boundary
term or set the value of the integral on a closed manifold to zero.
-/
namespace FromAxioms.EulerDensity
noncomputable section
open Matrix Curvature CharacteristicForm EulerPair FirstOrderAction EulerContractions
variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (δ : Fin 4 → Derivation ℝ A A) (Γ : Conn 4 A) (q : Block A)

def mixed : Tensor A := fun i j => curvature δ Γ i j * q

def kretschmann := riemannSq (mixed δ Γ q)
def ricciSquared := pair (q * ricci δ Γ * q) (ricci δ Γ)

theorem contract : contraction (mixed δ Γ q) = (ricci δ Γ)ᵀ * q := by
  ext i j
  simp only [contraction,mixed,Matrix.of_apply,Matrix.mul_apply,transpose_apply,ricci,Finset.sum_mul]
  rw [Finset.sum_comm]

def polynomial :=
  kretschmann δ Γ q - 4*ricciSquared δ Γ q + (Curvature.scalar δ Γ q)^2

theorem identity {g : Block A} (hδ : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g*q = 1) (hc : Compatible δ Γ g) :
    alternating (mixed δ Γ q) = polynomial δ Γ q := by
  have hq := inverse_symm g q hg hi
  have hr : (ricci δ Γ)ᵀ = ricci δ Γ :=
    Matrix.ext fun i j => ricci_symm δ Γ g q hδ ht hg hi hc j i
  have ha (i j : Fin 4) : mixed δ Γ q i j = -mixed δ Γ q j i := by
    rw [mixed,mixed,curvature_antisymm δ Γ i j,Matrix.neg_mul]
  have hsq : contractedSq (mixed δ Γ q) = ricciSquared δ Γ q := by
    rw [contractedSq,contract,hr,ricciSquared,pair_comm,pair,sum_inverse_eq_trace _ hr]
    simp only [Matrix.mul_assoc]
  have hs : doubleTrace (mixed δ Γ q) = Curvature.scalar δ Γ q := by
    rw [doubleTrace,contract,hr,trace_mul_comm,Curvature.scalar,sum_inverse_eq_trace _ hq]
  rw [euler _ ha (Maxwell.raised_curvature_antisymm δ Γ g q hδ hg hi hc),hsq,hs]
  rfl

variable {D : I → Derivation ℝ A A} {G : I → Block A} {g vq : Block A} {v : A}

theorem density (h : MetricFamily D G vq g v) (ht : TorsionFree (spatial G)) :
    v * polynomial (spatial D) (spatial G) vq =
      4 * fourForm (paired D G (pairing v vq)) 1 2 3 4 := by
  rw [← identity (spatial D) (spatial G) vq (fun i j => h.commute i.succ j.succ)
    ht h.symm h.inverse (fun i => h.parallel i.succ)]
  let K := mixed (spatial D) (spatial G) vq
  change v * (8 * (pf (K 0 1) (K 2 3) - pf (K 0 2) (K 1 3) + pf (K 0 3) (K 1 2))) =
    4 * (2 * (v * pf (K 0 1) (K 2 3) - v * pf (K 0 2) (K 1 3) + v * pf (K 0 3) (K 1 2)))
  ring

theorem euler_variation (h : MetricFamily D G vq g v) (ht : TorsionFree (spatial G)) :
    D 0 (v * polynomial (spatial D) (spatial G) vq) =
      div D (fun i => 4 * flux (paired D G (pairing v vq)) i) := by
  have mul_four (i : I) (x : A) : D i (4*x) = 4 * D i x := by
    have he : D i 4 = 0 := by
      rw [← map_ofNat (algebraMap ℝ A) 4,Derivation.map_algebraMap]
    simp [Derivation.leibniz,he]
  rw [density h ht,mul_four,EulerPair.variation h]
  simp only [div,spatial,mul_four,Finset.mul_sum]

end
end FromAxioms.EulerDensity
