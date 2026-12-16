import FromAxioms.MaxwellOverlap
import FromAxioms.Links

/-!
# Both Maxwell equations on a chart overlap and the flat operator

The homogeneous equation transforms as a three-form without requiring
a single potential on the entire region. In an inertial frame the current
of an arbitrary potential agrees with the flat potential operator.
-/

namespace FromAxioms.MaxwellCovariance
noncomputable section
open CoordinateChange Maxwell Matrix Curvature
variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}
  {δ : Fin n → Derivation ℝ A A} {D : Fin n → Derivation ℝ B B}
  (C : Overlap δ D)

def triple (f : Fin n → Fin n → Fin n → A) (a b c : Fin n) :=
  ∑ i, ∑ j, ∑ k, C.J i a * C.J j b * C.J k c * C.pull (f i j k)

theorem rotate (f : Fin n → Fin n → Fin n → A) (a b c : Fin n) :
    triple C f b c a = triple C (fun i j k => f j k i) a b c := by
  unfold triple
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (Γ : Fin n → Mat n A) (F : Mat n A)

theorem transformed (a b c : Fin n) :
    nablaLow D (C.change Γ) a (C.low F) b c =
      triple C (fun i j k => nablaLow δ Γ i F j k) a b c := by
  rw [C.derivative,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,triple]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Matrix.smul_apply,
    smul_eq_mul,AlgHom.mapMatrix_apply,Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def cyclic (δ : Fin n → Derivation ℝ A A) (F : Mat n A) (a b c : Fin n) :=
  δ a (F b c) + δ b (F c a) + δ c (F a b)

theorem skew (h : Fᵀ = -F) : (C.low F)ᵀ = -(C.low F) := by
  have he : (C.pull.mapMatrix F)ᵀ = -(C.pull.mapMatrix F) := by
    change C.pull.mapMatrix Fᵀ = _
    rw [h,map_neg]
  rw [Overlap.low,transpose_mul,transpose_mul,transpose_transpose,he,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

theorem homogeneous (ht : TorsionFree Γ) (hf : Fᵀ = -F) (a b c : Fin n) :
    cyclic D (C.low F) a b c = triple C (cyclic δ F) a b c := by
  unfold cyclic
  rw [← cyclic_covariant_eq_partial _ _ (C.torsion ht) _ (skew C F hf),
    transformed,transformed,transformed,rotate C _ a b c,rotate C _ b c a,rotate C _ a b c]
  simp only [triple,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add,← mul_add,← map_add,← map_add,cyclic_covariant_eq_partial _ _ ht _ hf]

def Equations (δ : Fin n → Derivation ℝ A A) (g q F : Mat n A) (j : Fin n → A) :=
  Fᵀ = -F ∧ (∀ a b c, cyclic δ F a b c = 0) ∧ current δ (leviCivita δ g q) q F = j

theorem covariance {g q : Mat n A} (hg : gᵀ = g) (hi : g*q = 1) {j : Fin n → A}
    (h : Equations δ g q F j) :
    Equations D (C.low g) (C.high q) (C.low F) (C.covector j) := by
  refine ⟨skew C F h.1,?_,?_⟩
  · intro a b c
    rw [homogeneous C _ F (leviCivita_torsion_free δ g q hg) h.1]
    simp [triple,h.2.1]
  · rw [C.connection hg hi,C.source,h.2.2]

theorem potential {g q : Mat n A} (hg : gᵀ = g) (hi : g*q = 1) (P : Fin n → A) :
    current D (leviCivita D (C.low g) (C.high q)) (C.high q)
        (fieldStrength D (C.covector P)) =
      C.covector (current δ (leviCivita δ g q) q (fieldStrength δ P)) := by
  rw [C.connection hg hi,C.field,C.source]

theorem inertial (d : Fin 4 → Derivation ℝ A A) (hc : Commuting d) (P : Fin 4 → A) :
    current d 0 flat (fieldStrength d P) = Links.potentialOperator d 1 (-1) P := by
  funext i
  rw [Links.potentialOperator_maxwell d hc,one_smul]
  simp [current,divergence,nablaLow,flat_apply,Forces.eta,apply_ite (algebraMap ℝ A),ite_mul,Algebra.smul_def]

theorem inertial_metric (d : Fin 4 → Derivation ℝ A A) (hc : Commuting d) (P : Fin 4 → A) :
    current d (leviCivita d flat flat) flat (fieldStrength d P) =
      Links.potentialOperator d 1 (-1) P := by
  have hs : (flat : Mat 4 A)ᵀ = flat := by
    ext i j
    rw [Matrix.transpose_apply,flat_apply,flat_apply,eta_comm]
  have e : leviCivita d flat flat = 0 := funext fun i =>
    (leviCivita_unique d 0 flat flat hs flat_mul_flat zero_torsion_free (zero_compatible_flat d) i).symm
  rw [e,inertial d hc]

end
end FromAxioms.MaxwellCovariance
