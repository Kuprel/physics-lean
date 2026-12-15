import FromAxioms.Maxwell

/-!
# Optical rays from a wave phase

Work on a regular coordinate patch. The phase gradient k is a covector.
Its metric dual is the ray velocity. A symmetric metric connection carries
the eikonal equation into the affine geodesic equation. No path or action
principle is needed for this step.
-/

namespace FromAxioms.OpticalPhase
open Matrix Curvature Maxwell

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
variable (g q : Matrix (Fin n) (Fin n) A)

def pair (k a : Fin n → A) := ∑ i, ∑ j, q i j * (k i * a j)

def along (k a : Fin n → A) (d : Fin n) :=
  pair q k (fun j => nablaCo δ Γ j a d)

def outer (k a : Fin n → A) : Matrix (Fin n) (Fin n) A := fun i j => k i * a j

omit [Algebra ℝ A] in
theorem swap (hs : qᵀ = q) (k a : Fin n → A) : pair q k a = pair q a k := by
  unfold pair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [entry_symm hs i j, mul_comm (k i)]

theorem tensor_rule (e : Fin n) (k a : Fin n → A) (i j : Fin n) :
    nablaLow δ Γ e (outer k a) i j =
      nablaCo δ Γ e k i * a j + k i * nablaCo δ Γ e a j := by
  simp only [nablaLow, dMat_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply,
    outer, Derivation.leibniz, smul_eq_mul, nablaCo, sub_mul, mul_sub, Finset.sum_mul,
    Finset.mul_sum]
  have h : ∑ x, k i * a x * Γ e x j = ∑ x, k i * (Γ e x j * a x) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [h]
  simp only [mul_assoc]
  ring

theorem derivative (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (i : Fin n) (k a : Fin n → A) :
    δ i (pair q k a) = pair q (nablaCo δ Γ i k) a + pair q k (nablaCo δ Γ i a) := by
  have h := (trace_nablaLow δ Γ g q hg hi hc i (outer k a)).symm
  simp only [tensor_rule, mul_add, Finset.sum_add_distrib] at h
  exact h

theorem hessian (hd : Commuting δ) (ht : TorsionFree Γ) (S : A) (i j : Fin n) :
    nablaCo δ Γ i (grad δ S) j = nablaCo δ Γ j (grad δ S) i := by
  have h := fieldStrength_eq_covariant δ Γ ht (grad δ S) i j
  simp only [fieldStrength_apply, grad, hd i j S, sub_self] at h
  exact sub_eq_zero.mp h.symm

/-- A null wave normal is tangent to its wave front and parallel along itself. -/
theorem geodesic (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (S : A) (h : pair q (grad δ S) (grad δ S) = 0) (d : Fin n) :
    along δ Γ q (grad δ S) (grad δ S) d = 0 := by
  have e := derivative δ Γ g q hg hi hc d (grad δ S) (grad δ S)
  rw [h, map_zero, swap q (inverse_symm g q hg hi) (nablaCo δ Γ d (grad δ S))] at e
  have eq : (fun j => nablaCo δ Γ j (grad δ S) d) = nablaCo δ Γ d (grad δ S) :=
    funext fun j => hessian δ Γ hd ht S j d
  rw [along, eq]
  exact Curvature.eq_zero_of_eq_neg (eq_neg_of_add_eq_zero_left e.symm)

end FromAxioms.OpticalPhase
