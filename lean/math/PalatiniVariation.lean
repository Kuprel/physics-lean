import math.FirstOrderAction

/-!
# The Einstein equation from variation of the completed action

The connection part of the Ricci variation is a covariant divergence.
For a metric connection and its volume density this is an ordinary
boundary term. Local stationarity against symmetric inverse metric tests
then gives Einstein's equation, with matter and a cosmological term.
-/
namespace Theory.PalatiniVariation
open Matrix Curvature FirstOrderAction
noncomputable section
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin n → Derivation ℝ A A) (Γ P : Conn n A)

def correction (Γ K : Conn n A) (a : Fin n) :=
  (Γ a).trace • K a - (Γ a)ᵀ * K a - K a * Γ a

omit [Algebra ℝ A] in
private theorem correction_eq (ht : TorsionFree Γ) (b d : Fin n) :
    (∑ a, (correction Γ (current P) a) b d) =
    product Γ P b d + product P Γ b d := by
  simp only [correction,current,product,Matrix.sub_apply,of_apply,Matrix.smul_apply,
    smul_eq_mul, Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sub_mul,mul_sub,
    Finset.sum_sub_distrib,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h₁ : (∑ x, (∑ i, Γ x i i) * P d x b) = ∑ x, ∑ j, Γ x x j * P d j b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ht j i i]
  have h₂ : (∑ x, (∑ r, P r r b) * Γ x x d) = (∑ i, Γ d i i) * ∑ r, P r r b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ht i i d,mul_comm]
  have h₃ : (∑ x, ∑ j, if x = d then Γ x j b * ∑ r, P r r j else 0) =
      ∑ x, ∑ j, P x x j * Γ d j b := by
    rw [Finset.sum_eq_single d]
    · simp only [ite_true,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro x _ hx
      simp [hx]
    · simp
  have h₄ : (∑ x, ∑ j, P j x b * Γ x j d) = ∑ x, ∑ j, Γ d x j * P x j b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ht j i d,mul_comm]
  have h₅ : (∑ x, ∑ j, Γ x j b * P d x j) = ∑ x, ∑ j, P d x j * Γ x j b :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h₁,h₂,h₃,h₄,h₅]
  ring

theorem variation (ht : TorsionFree Γ) :
    linear δ P + product Γ P + product P Γ =
      ∑ a, (dMat (δ a) (current P a) + correction Γ (current P) a) := by
  rw [linear_current, Finset.sum_add_distrib,add_assoc]
  congr 1
  ext b d
  rw [Matrix.sum_apply,Matrix.add_apply,correction_eq Γ P ht]

omit [Algebra ℝ A] in
private theorem move_left (X H M : Mat n A) : pair H (Xᵀ * M) = pair (X * H) M := by
  simp only [pair,Matrix.mul_apply,transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i k => ∑ j, (X i j * H j k) * M i k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Algebra ℝ A] in
private theorem move_right (X H M : Mat n A) : pair H (M * X) = pair (H * Xᵀ) M := by
  simp only [pair,Matrix.mul_apply,transpose_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Algebra ℝ A] in
theorem sub_pair (X H M : Mat n A) : pair (X - H) M = pair X M - pair H M := by
  simp [pair,sub_mul,Finset.sum_sub_distrib]

omit [Algebra ℝ A] in
theorem pair_sub (X H M : Mat n A) : pair X (H - M) = pair X H - pair X M := by
  simp [pair,mul_sub,Finset.sum_sub_distrib]


variable (g gi : Mat n A) (s : A)

/-- Volume element in a metric chart, specified by its logarithmic derivative. -/
def Volume : Prop := ∀ a, δ a s = (Γ a).trace * s

theorem density_rule (hi : g * gi = 1) (hc : Compatible δ Γ g)
    (hv : Volume δ Γ s) (a : Fin n) :
    dMat (δ a) (s • gi) =
    (Γ a).trace • (s • gi) - Γ a * (s • gi) - (s • gi) * (Γ a)ᵀ := by
  rw [dMat_smul,hv a,dMat_inverse δ Γ g gi hi hc a, smul_sub,smul_neg,
      Matrix.mul_smul, Matrix.smul_mul,smul_smul]
  abel

theorem palatini (hi : g * gi = 1) (ht : TorsionFree Γ)
    (hc : Compatible δ Γ g) (hv : Volume δ Γ s) :
    pair (s • gi) (linear δ P + product Γ P + product P Γ) = boundary δ P (s • gi) := by
  rw [variation δ Γ P ht, pair_sum]
  unfold boundary
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [derivative_pair, density_rule δ Γ g gi s hi hc hv, correction, pair_add, pair_sub,
    pair_sub,sub_pair,sub_pair,move_left,move_right, pair_smul, pair_comm _ (_ • _), pair_smul]
  rw [pair_comm (current P a), pair_smul (Γ a).trace]
  ring


/-- Inverse-metric variation B. The second term is the contribution of
the volume determinant. -/
def densityChange (B : Mat n A) :=
  s • (B - ((1/2 : ℝ) • pair B g) • gi)

/-- The coefficient of the first variation with the cosmological and
matter terms included. The stress convention is fixed by the last term. -/
def first (B : Mat n A) (Λ : A) (κ : ℝ) (T : Mat n A) :=
  pair (densityChange g gi s B) (ricci δ Γ) +
    pair (s • gi) (linear δ P + product Γ P + product P Γ) +
    s * pair B (Λ • g - κ • T)

theorem bulk_boundary (hi : g * gi = 1) (ht : TorsionFree Γ)
    (hc : Compatible δ Γ g) (hv : Volume δ Γ s) (B : Mat n A)
    (Λ : A) (κ : ℝ) (T : Mat n A) :
    first δ Γ P g gi s B Λ κ T =
      boundary δ P (s • gi) + s * pair B (einstein δ Γ g gi + Λ • g - κ • T) := by
  rw [first,palatini δ Γ P g gi s hi ht hc hv,densityChange,pair_smul,sub_pair,
    pair_smul,einstein,pair_sub,pair_sub,pair_add,pair_sub,pair_comm B (((1/2 : ℝ) • Curvature.scalar δ Γ gi) • g),pair_smul,
    pair_comm g B, show Curvature.scalar δ Γ gi = pair gi (ricci δ Γ) from rfl]
  simp only [Algebra.smul_def]
  ring

/-- Local stationarity after subtracting the explicit boundary term.
P can be any induced change of connection for the given metric test. -/
def Stationary (Λ : A) (κ : ℝ) (T : Mat n A) :=
  ∀ B : Mat n A, Bᵀ = B → ∃ Q : Conn n A,
    first δ Γ Q g gi s B Λ κ T = boundary δ Q (s • gi)

omit [Algebra ℝ A] in
private theorem entry (X : Mat n A) (i j : Fin n) :
    pair (Matrix.single i j 1) X = X i j := by
  simp [pair,Matrix.single_apply,ite_and,ite_mul]

theorem equation (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1) (ht : TorsionFree Γ)
    (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s)
    (Λ : A) (κ : ℝ) (T : Mat n A) (hT : Tᵀ = T) :
    Stationary δ Γ g gi s Λ κ T ↔ einstein δ Γ g gi + Λ • g = κ • T := by
  constructor
  · intro h
    let X := einstein δ Γ g gi + Λ • g - κ • T
    have hx : Xᵀ = X := by
      simp only [X,transpose_sub,transpose_add,transpose_smul,hT,hg,
        einstein_symm δ Γ g gi hδ ht hg hi hc]
    apply sub_eq_zero.mp
    change X = 0
    ext i j
    let B : Mat n A := Matrix.single i j 1 + Matrix.single j i 1
    obtain ⟨Q,hQ⟩ := h B (by simp [B,add_comm])
    rw [bulk_boundary δ Γ Q g gi s hi ht hc hv] at hQ
    have he : s * pair B X = 0 := add_left_cancel (hQ.trans (add_zero _).symm)
    have hz := hs.mul_left_cancel (he.trans (mul_zero s).symm)
    have hij : X j i = X i j := congrFun (congrFun hx i) j
    unfold B at hz
    rw [add_pair, entry,entry,hij,← two_smul ℝ] at hz
    have hf := congrArg (fun a : A => (1/2 : ℝ) • a) hz
    simpa [smul_smul] using hf
  · intro h B _
    refine ⟨0, ?_⟩
    rw [bulk_boundary δ Γ 0 g gi s hi ht hc hv, h, sub_self]
    simp [pair]

end
end Theory.PalatiniVariation
