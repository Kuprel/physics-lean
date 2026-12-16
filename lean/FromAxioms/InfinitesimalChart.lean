import FromAxioms.CurvedVariation

/-!
# Infinitesimal coordinate changes

The vector field X generates the pullback convention, so a scalar
changes by X(f). The extra term in the connection transformation
is the Hessian of X. Recognize it by differentiating torsion freedom
and metric compatibility.
-/

namespace FromAxioms.InfinitesimalChart
noncomputable section
open Curvature Matrix
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
open MetricJets
variable (δ : Fin n → Derivation ℝ A A)
variable (X : Fin n → A)

def along : Derivation ℝ A A := ∑ i, X i • δ i

theorem along_apply (f : A) : along δ X f = ∑ i, X i * δ i f := by
  let ev : Derivation ℝ A A →+ A :=
    { toFun := fun d => d f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev (fun i => X i • δ i) Finset.univ

def jac : Mat n A := fun a b => δ b (X a)

def mix (B : Mat n A) (Γ : Conn n A) (i : Fin n) := ∑ a, B a i • Γ a

def lie (S : Mat n A) : Mat n A :=
  dMat (along δ X) S + (jac δ X)ᵀ * S + S * jac δ X

def shift (Γ : Conn n A) : Conn n A := fun i =>
  dMat (along δ X) (Γ i) + mix (jac δ X) Γ i + gaugeD δ Γ i (jac δ X)

theorem commute (hd : Commuting δ) (i : Fin n) (S : Mat n A) :
    dMat (δ i) (dMat (along δ X) S) =
    dMat (along δ X) (dMat (δ i) S) + mix (jac δ X) (fun j => dMat (δ j) S) i := by
  ext a b
  simp only [dMat_apply, along_apply, map_sum, Derivation.leibniz, Matrix.add_apply,
    mix, jac, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hd i j, mul_comm (δ j (S a b))]

theorem symmetric {S : Mat n A} (hs : Sᵀ = S) : (lie δ X S)ᵀ = lie δ X S := by
  simp only [lie, transpose_add, transpose_mul, transpose_transpose, ← dMat_transpose, hs]
  abel

theorem torsion (hd : Commuting δ) {Γ : Conn n A} (ht : TorsionFree Γ) :
    TorsionFree (shift δ X Γ) := by
  intro i a b
  simp only [shift, mix, gaugeD, jac, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.smul_apply, dMat_apply, smul_eq_mul, ht i a b, hd i b]
  have e (i b : Fin n) : (∑ j, δ i (X j) * Γ j a b) = ∑ j, Γ b a j * δ i (X j) :=
    Finset.sum_congr rfl fun j _ => by rw [ht j a b, mul_comm]
  have e' (j : Fin n) := ht i j b
  simp only [e, e']
  abel

theorem mix_metric {g : Mat n A} {Γ : Conn n A} (hc : Compatible δ Γ g)
    (B : Mat n A) (i : Fin n) :
    mix B (fun j => dMat (δ j) g) i = (mix B Γ i)ᵀ * g + g * mix B Γ i := by
  simp only [mix, hc _, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]

theorem compatible (hd : Commuting δ) {g : Mat n A} {Γ : Conn n A} (hc : Compatible δ Γ g)
    (i : Fin n) :
    dMat (δ i) (lie δ X g) =
      (shift δ X Γ i)ᵀ * g + (Γ i)ᵀ * lie δ X g + (lie δ X g * Γ i + g * shift δ X Γ i) := by
  unfold lie shift gaugeD
  rw [dMat_add, dMat_add, commute δ X hd, mix_metric δ hc, dMat_mul, dMat_mul, hc,
    dMat_add, dMat_mul, dMat_mul]
  simp only [transpose_add, transpose_sub, transpose_mul, dMat_transpose]
  noncomm_ring

theorem connection_lie (hd : Commuting δ) {g q : Mat n A} (hg : gᵀ = g) (hi : g * q = 1) :
    connectionChange δ g q (lie δ X g) = shift δ X (leviCivita δ g q) :=
  determined δ hg hi (symmetric δ X hg) (leviCivita_torsion_free δ g q hg)
    (leviCivita_compatible δ g q hg hi) (torsion δ X hd (leviCivita_torsion_free δ g q hg))
    (compatible δ X hd (leviCivita_compatible δ g q hg hi))

end
end FromAxioms.InfinitesimalChart
