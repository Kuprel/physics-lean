import FromAxioms.InfinitesimalChart

/-!
# Coordinate perturbations of curvature

The third derivatives of the generator commute. The second derivatives
cancel against the connection terms. What remains is the derivative along
X and one Jacobian term for each tensor slot.
-/
namespace FromAxioms.LieCurvature
noncomputable section
open Curvature Matrix
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
open MetricJets
variable (δ : Fin n → Derivation ℝ A A)
variable (X : Fin n → A)

open InfinitesimalChart CurvedVariation

theorem differentiate_mix (Γ : Conn n A) (i j : Fin n) :
    dMat (δ i) (mix (jac δ X) Γ j) =
      (∑ a, δ i (δ j (X a)) • Γ a) + mix (jac δ X) (fun a => dMat (δ i) (Γ a)) j := by
  simp only [mix, jac, dMat_sum, dMat_smul, Finset.sum_add_distrib]

theorem lower (B : Mat n A) (Γ : Conn n A) (i j : Fin n) :
    mix B (fun a => curvature δ Γ a j) i + mix B (curvature δ Γ i) j =
      mix B (fun a => dMat (δ a) (Γ j)) i - mix B (fun a => dMat (δ j) (Γ a)) i +
      (mix B Γ i * Γ j - Γ j * mix B Γ i) +
      (mix B (fun a => dMat (δ i) (Γ a)) j - mix B (fun a => dMat (δ a) (Γ i)) j) +
      (Γ i * mix B Γ j - mix B Γ j * Γ i) := by
  simp only [mix, curvature, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  abel

theorem transformation (hd : Commuting δ) (Γ : Conn n A) (i j : Fin n) :
    riemannChange δ Γ (shift δ X Γ) i j =
      dMat (along δ X) (curvature δ Γ i j) +
      (curvature δ Γ i j * jac δ X - jac δ X * curvature δ Γ i j) +
      (mix (jac δ X) (fun a => curvature δ Γ a j) i + mix (jac δ X) (curvature δ Γ i) j) := by
  rw [lower]
  simp only [riemannChange, curvature, shift, gaugeD, dMat_add, dMat_sub, dMat_mul,
    commute δ X hd, differentiate_mix]
  rw [dMat_comm hd i j (jac δ X)]
  simp only [hd i j]
  noncomm_ring

omit [Algebra ℝ A] in
theorem contracted (R : Fin n → Fin n → Mat n A) (B : Mat n A) (b d : Fin n) :
    (∑ a, ((R a d * B - B * R a d) +
      (mix B (fun l => R l d) a + mix B (R a) d)) a b) =
      (Bᵀ * contraction R + contraction R * B) b d := by
  simp only [contraction, mix, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a l => B a l * R a d l b),
      Finset.sum_comm (f := fun a l => R a d a l * B l b),
      Finset.sum_comm (f := fun a l => B l d * R a l a b)]
  simp_rw [mul_comm (B _ b), mul_comm (B _ d)]
  abel

theorem ricci_lie (hd : Commuting δ) {g q : Mat n A} (hg : gᵀ = g) (hi : g * q = 1) :
    ricciChange δ g q (lie δ X g) = lie δ X (ricci δ (leviCivita δ g q)) := by
  rw [ricciChange, connection_lie δ X hd hg hi]
  let Γ := leviCivita δ g q
  ext b d
  simp only [contraction, transformation δ X hd, add_assoc]
  let R := curvature δ Γ
  let B := jac δ X
  let C (a : Fin n) := (R a d * B - B * R a d) +
    (mix B (fun l => R l d) a + mix B (R a) d)
  change (∑ a, ((along δ X) (R a d a b) + C a a b)) = _
  rw [Finset.sum_add_distrib, ← map_sum, contracted R B, lie, add_assoc]
  rfl

theorem inverse_lie {g q : Mat n A} (hi : g * q = 1) :
    invChange q (lie δ X g) = dMat (along δ X) q - jac δ X * q - q * (jac δ X)ᵀ := by
  have hl := inverse_left g q hi
  have he := congrArg (dMat (along δ X)) hi
  rw [dMat_mul, dMat_one] at he
  have hq := congrArg (q * ·) he
  simp only [mul_add, ← mul_assoc, hl, one_mul, mul_zero] at hq
  rw [invChange, lie, mul_add, mul_add, add_mul, add_mul, ← mul_assoc, ← mul_assoc,
    hl, one_mul, mul_assoc (q * (jac δ X)ᵀ), hi, mul_one]
  rw [eq_neg_of_add_eq_zero_left hq]
  abel

omit [Algebra ℝ A] in
theorem trace_pair (q S : Mat n A) : pairing q S = (q * Sᵀ).trace := by
  simp [pairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem scalar_lie (hd : Commuting δ) {g q : Mat n A} (hg : gᵀ = g) (hi : g * q = 1) :
    scalarChange δ g q (lie δ X g) = along δ X (Curvature.scalar δ (leviCivita δ g q) q) := by
  let S := ricci δ (leviCivita δ g q)
  rw [scalarChange, ricci_lie δ X hd hg hi, inverse_lie δ X hi]
  change pairing _ S + pairing q (lie δ X S) = along δ X (pairing q S)
  simp only [trace_pair, map_trace, lie, dMat_mul, dMat_transpose, transpose_add,
    transpose_mul, transpose_transpose, sub_mul, mul_add, ← mul_assoc, trace_add, trace_sub]
  rw [Matrix.trace_mul_cycle q Sᵀ (jac δ X)]
  abel

theorem einstein_lie (hd : Commuting δ) {g q : Mat n A} (hg : gᵀ = g) (hi : g * q = 1) :
    einsteinChange δ g q (lie δ X g) = lie δ X (einstein δ (leviCivita δ g q) g q) := by
  rw [einsteinChange, ricci_lie δ X hd hg hi, scalar_lie δ X hd hg hi]
  simp only [lie, einstein, dMat_sub, dMat_smul,
    show ∀ f, along δ X ((1/2 : ℝ) • f) = (1/2 : ℝ) • along δ X f from
      fun f => (along δ X).toLinearMap.map_smul _ f, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add]
  abel

/-- A coordinate perturbation need not give zero on a curved background.
It gives precisely the Lie derivative of the unperturbed tensor. -/
theorem smooth_coordinate_change (Y : Fin n → SmoothFn n) {g q : Mat n (SmoothFn n)}
    (hg : gᵀ = g) (hi : g * q = 1) :
    let D := smoothD n
    let h := lie D Y g
    let Γ := leviCivita D g q
    ricciChange D g q h = lie D Y (ricci D Γ) ∧
      einsteinChange D g q h = lie D Y (einstein D Γ g q) :=
  ⟨ricci_lie _ Y (smoothD_commuting n) hg hi, einstein_lie _ Y (smoothD_commuting n) hg hi⟩

end
end FromAxioms.LieCurvature
