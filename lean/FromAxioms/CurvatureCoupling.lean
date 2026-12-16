import FromAxioms.MaxwellCovariance

/-!
# Where the first-order restriction matters

The law ∇ᵃ[(1 + R)Fₐᵦ] = jᵦ is covariant and gauge invariant and
conserves charge. It agrees with every flat test. In particular those
conditions alone do not force minimal coupling in the general metric
calculus. This example uses units in which the coefficient of R is one.
-/
namespace FromAxioms.CurvatureCoupling
noncomputable section
open Matrix CoordinateChange Maxwell Curvature

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Mat n A) (q : Mat n A) (P : Fin n → A)

def modified := current δ Γ q ((1 + Curvature.scalar δ Γ q) • fieldStrength δ P)

theorem gauge (hc : Commuting δ) (χ : A) :
    modified δ Γ q (P + grad δ χ) = modified δ Γ q P := by
  rw [modified,gauge_invariant δ hc,modified]

theorem conserved {g : Mat n A} (hδ : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g*q = 1) (hc : Compatible δ Γ g) :
    covDiv δ Γ q (modified δ Γ q P) = 0 := by
  apply charge_conservation δ Γ g q hδ ht hg hi hc
  rw [transpose_smul,fieldStrength_antisymm,smul_neg]

theorem covariant {D : Fin n → Derivation ℝ B B} (C : Overlap δ D) :
    modified D (C.change Γ) (C.high q) (C.covector P) = C.covector (modified δ Γ q P) := by
  have hs (a : A) (M : Mat n A) : C.pull.mapMatrix (a • M) =
      C.pull a • C.pull.mapMatrix M := by
    ext i j
    simp [AlgHom.mapMatrix_apply]
  rw [modified,C.scalar_change,C.field,modified,← C.source]
  simp only [Overlap.low,hs,map_add,map_one,Matrix.mul_smul,Matrix.smul_mul]

theorem flat_agreement : modified δ 0 q P = current δ 0 q (fieldStrength δ P) := by
  rw [modified,scalar_zero_connection,add_zero,one_smul]

theorem different :
    modified planeD hypConnection hypInverse hypPotential ≠
      current planeD hypConnection hypInverse (fieldStrength planeD hypPotential) := by
  intro h
  rw [modified,hyp_scalar,show (1 + (-2) : MvPolynomial (Fin 2) ℝ) = -1 by ring,
    neg_one_smul] at h
  apply curved_example_has_current.2
  funext d
  have hd := congrFun h d
  have hn (i : Fin 2) (F : Mat 2 (MvPolynomial (Fin 2) ℝ)) :
      nablaLow planeD hypConnection i (-F) = -nablaLow planeD hypConnection i F := by
    rw [nablaLow,nablaLow,dMat_neg,Matrix.mul_neg,Matrix.neg_mul]
    abel
  simp only [current,divergence,hn,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib] at hd
  exact neg_eq_self.mp hd

end
end FromAxioms.CurvatureCoupling
