import FromAxioms.DensityVariation

/-!
# First variation of the completed spin-two action

Compute the increment in a real algebra with a constant square-zero
parameter. The density, connection, cosmological and matter variations
give exactly the local metric coefficient, times the gravitational
normalization. The final stationarity equivalence concerns coefficients
and therefore never cancels a nilpotent.
-/
namespace FromAxioms.SpinTwoVariation

open Matrix Curvature FirstOrderAction PalatiniVariation SpinTwoSource DensityVariation
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
  (δ : Fin n → Derivation ℝ A A) (Γ P : Conn n A)
  (g gi B η : Mat n A) (s t Λ : A) (κ : ℝ)

omit [Algebra ℝ A] in
theorem left (t : A) : product (t • P) Γ = t • product P Γ := by
  ext b d
  simp only [product,of_apply,Pi.smul_apply,Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_sub]

omit [Algebra ℝ A] in
theorem right (t : A) : product Γ (t • P) = t • product Γ P := by
  ext b d
  simp only [product,of_apply,Pi.smul_apply,Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_sub]

theorem curvature (ht : t^2 = 0) (hc : ∀ i, δ i t = 0) :
    ricci δ (Γ + t • P) =
      ricci δ Γ + t • (linear δ P + product Γ P + product P Γ) := by
  have l : linear δ (t • P) = t • linear δ P := by
    ext i j
    simp only [linear,of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
      Derivation.leibniz,hc,mul_zero,add_zero,Finset.mul_sum,mul_sub]
  rw [increment,l,right,left,left,right,smul_smul,← sq,ht,zero_smul,add_zero,smul_add,smul_add]

omit [Algebra ℝ A] in
theorem pair_step (D K R S : Mat n A) (ht : t^2 = 0) :
    pair (D + t • K) (R + t • S) = pair D R + t * (pair K R + pair D S) := by
  rw [add_pair,pair_smul,pair_add,pair_add,pair_comm D (t • S),pair_smul,pair_comm S D,
    pair_comm K (t • S),pair_smul,pair_comm S K]
  linear_combination pair K S * ht

/-- The field is the displacement of the inverse metric density from η. -/
def total (matter : A) :=
  restored δ Γ κ η (s • gi - η) (interaction Γ κ) -
    scale κ • (2 * Λ * s) + matter

theorem reduced (matter : A) : total δ Γ gi η s Λ κ matter =
    scale κ • (pair (s • gi) (ricci δ Γ) - 2 * Λ * s) + matter := by
  rw [total,completed,add_sub_cancel,smul_sub]

theorem cosmo : -(2 * Λ * volumeRate g B s) = s * pair B (Λ • g) := by
  rw [volumeRate, pair_comm B (Λ • g), pair_smul, pair_comm g B,
    show -(2 * Λ * (-((1/2 : ℝ) • pair B g) * s)) =
      s * (Λ * (2 * ((1/2 : ℝ) • pair B g))) by ring, twice]

theorem matter_scale (hκ : κ ≠ 0) (T : Mat n A) :
    scale κ • (s * pair B (κ • T)) = (1/2 : ℝ) • (s * pair B T) := by
  rw [pair_comm B (κ • T), pair_real, pair_comm T B, mul_smul_comm, smul_smul,
    (normalization κ hκ (scale κ)).mpr rfl]

/-- No condition is imposed on the change of connection except that
the parameter is constant in the spacetime directions. -/
theorem increment_total (hg : gᵀ = g) (hi : g * gi = 1) (hs : IsUnit s)
    (ht : t^2 = 0) (hc : ∀ i, δ i t = 0) (hκ : κ ≠ 0)
    (v : A) (hv : (s + t*v)^2 * (gi + t • B).det = s^2 * gi.det)
    (T : Mat n A) (m m' : A)
    (hm : m' = m + t * ((-1/2 : ℝ) • (s * pair B T))) :
    total δ (Γ + t • P) (gi + t • B) η (s + t*v) Λ κ m' =
      total δ Γ gi η s Λ κ m + t * (scale κ • first δ Γ P g gi s B Λ κ T) := by
  rw [reduced,reduced,density g gi B s t hg hi ht hs v hv,curvature δ Γ P t ht hc,
    pair_step _ _ _ _ _ ht,(volume g gi B s t hg hi ht hs v).mp hv,hm]
  have hc' : 2 * Λ * (s + t * volumeRate g B s) = 2 * Λ * s - t * (s * pair B (Λ • g)) := by
    rw [← cosmo]
    ring
  rw [hc',first,pair_sub,mul_sub]
  have h := matter_scale B s κ hκ T
  simp only [smul_add, smul_sub, ← mul_smul_comm] at h ⊢
  rw [h]
  rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by norm_num, neg_smul]
  ring

def electromagnetic (F : Mat n A) := (-1/4 : ℝ) • (s * Maxwell.invariant gi F)

theorem matter_increment (hg : gᵀ = g) (hi : g * gi = 1) (hs : IsUnit s)
    (ht : t^2 = 0) (v : A) (hv : (s + t*v)^2 * (gi + t • B).det = s^2 * gi.det)
    (F : Mat n A) (hf : Fᵀ = -F) (hb : Bᵀ = B) :
    electromagnetic (gi + t • B) (s + t*v) F = electromagnetic gi s F +
      t * ((-1/2 : ℝ) • (s * pair B (Maxwell.stress g gi F))) := by
  have hb' : (t • B)ᵀ = t • B := by rw [transpose_smul,hb]
  have z : Maxwell.invariant (t • B) F = 0 := by
    rw [MaxwellAction.contraction _ _ hb', Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, ht, zero_smul]
    simp [pair]
  rw [electromagnetic,electromagnetic, (volume g gi B s t hg hi ht hs v).mp hv,
    MaxwellAction.metric_increment gi F _ (inverse_symm g gi hg hi) hb' hf,z,add_zero,
    pair_smul, ← MaxwellAction.metric_stress, mul_smul_comm, ← smul_add]
  congr 1
  rw [volumeRate, ← mul_smul_comm (1/2 : ℝ) s (pair B g)]
  linear_combination -2 * ((1/2 : ℝ) • pair B g) * s * pair B (F * gi * Fᵀ) * ht

/-- With a Maxwell field the matter contribution can be computed from
the Lagrangian itself. The only remaining derivative of the connection
is a divergence. -/
theorem maxwell_bulk (hg : gᵀ = g) (hi : g * gi = 1) (hs : IsUnit s)
    (hΓ : TorsionFree Γ) (hgΓ : Compatible δ Γ g) (hsΓ : Volume δ Γ s)
    (ht : t^2 = 0) (hc : ∀ i, δ i t = 0) (hκ : κ ≠ 0)
    (v : A) (hv : (s + t*v)^2 * (gi + t • B).det = s^2 * gi.det)
    (F : Mat n A) (hf : Fᵀ = -F) (hb : Bᵀ = B) :
    total δ (Γ + t • P) (gi + t • B) η (s + t*v) Λ κ
        (electromagnetic (gi + t • B) (s + t*v) F) =
      total δ Γ gi η s Λ κ (electromagnetic gi s F) +
      t * (scale κ • (boundary δ P (s • gi) +
        s * pair B (einstein δ Γ g gi + Λ • g - κ • Maxwell.stress g gi F))) := by
  rw [increment_total δ Γ P g gi B η s t Λ κ hg hi hs ht hc hκ v hv _ _ _
    (matter_increment g gi B s t hg hi hs ht v hv F hf hb),
    bulk_boundary δ Γ P g gi s hi hΓ hgΓ hsΓ]

theorem field_equation (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hΓ : TorsionFree Γ) (hgΓ : Compatible δ Γ g) (hs : IsUnit s)
    (hsΓ : Volume δ Γ s) (hκ : κ ≠ 0) (T : Mat n A) (hT : Tᵀ = T) :
    (∀ K : Mat n A, Kᵀ = K → ∃ Q : Conn n A,
      scale κ • first δ Γ Q g gi s K Λ κ T = scale κ • boundary δ Q (s • gi)) ↔
    einstein δ Γ g gi + Λ • g = κ • T := by
  rw [← equation δ Γ g gi s hδ hg hi hΓ hgΓ hs hsΓ Λ κ T hT]
  have hn : scale κ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hκ)
  constructor
  · intro h K hk
    obtain ⟨Q,hQ⟩ := h K hk
    exact ⟨Q,smul_right_injective A hn hQ⟩
  · intro h K hk
    obtain ⟨Q,hQ⟩ := h K hk
    exact ⟨Q,congrArg (scale κ • ·) hQ⟩

end
end FromAxioms.SpinTwoVariation
