import FromAxioms.PalatiniVariation

/-!
# Source and coupling of the normalized first-order spin-two field

Use the density as the independent variable. We hold the connection and
the field fixed when varying its background. The source convention is
δS = −½ B : τ. The overall coefficient is fixed relative to the matter
coupling κ, which is supplied by the model.

The physical requirement on the interaction is independence of how the
total density is split into background and field. Restore the linear
background term before changing that split. On a constant background this
term is precisely the divergence in `FirstOrderAction`. No ansatz for the
degree or coefficients of the interaction is required.
-/
namespace FromAxioms.SpinTwoSource

open Matrix Curvature FirstOrderAction PalatiniVariation
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A]

theorem entry (M : Mat n A) (i j : Fin n) : pair (Matrix.single i j 1) M = M i j := by
  simp [pair, Matrix.single_apply, ite_and, ite_mul]

theorem ext {S T : Mat n A} (h : ∀ B, pair B S = pair B T) : S = T := by
  ext i j
  simpa only [entry] using h (Matrix.single i j 1)

variable [Algebra ℝ A] (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A)
  (κ : ℝ) (η h : Mat n A)

def scale (κ : ℝ) := (2 * κ)⁻¹

theorem normalization (hκ : κ ≠ 0) (a : ℝ) :
    a * κ = 1/2 ↔ a = scale κ := by
  unfold scale
  rw [← one_div, eq_div_iff (mul_ne_zero two_ne_zero hκ)]
  constructor <;> intro h <;> linarith

theorem pair_real (a : ℝ) (B R : Mat n A) : pair (a • B) R = a • pair B R := by
  simp only [pair,Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum]

def quadratic := scale κ • free δ Γ η h

def source := (-2 * scale κ) • product Γ Γ

def Response (τ : Mat n A) : Prop :=
  ∀ (B : Mat n A) (t : A), quadratic δ Γ κ (η + t • B) h =
    quadratic δ Γ κ η h + t * ((-1/2 : ℝ) • pair B τ)

theorem contraction (B : Mat n A) :
    (-1/2 : ℝ) • pair B (source Γ κ) = scale κ • coupling Γ B := by
  rw [source, pair_comm, pair_real, smul_smul, pair_comm, coupling]
  congr 1
  ring

theorem response : Response δ Γ κ η h (source Γ κ) := by
  intro B t
  rw [contraction,quadratic,quadratic,free,free,add_pair,pair_smul,coupling]
  rw [mul_smul_comm, ← smul_add]
  congr 1
  abel

theorem unique_source : ∃! τ, Response δ Γ κ η h τ := by
  refine ⟨source Γ κ, response δ Γ κ η h, ?_⟩
  intro τ hτ
  apply ext
  intro B
  have k := (hτ B 1).symm.trans (response δ Γ κ η h B 1)
  rw [one_mul,one_mul,add_right_inj] at k
  exact smul_right_injective A (by norm_num : (-1/2 : ℝ) ≠ 0) k

/-- The same variation along the actual field is the background
response used by the unnormalized first-order calculation. -/
theorem along_field (t : A) : quadratic δ Γ κ (η + t • h) h =
    quadratic δ Γ κ η h + t * (scale κ • coupling Γ h) := by
  rw [quadratic,quadratic,background_response,smul_add,mul_smul_comm]

/-- Include the background term before varying the split. -/
def restored (I : Mat n A → A) :=
  quadratic δ Γ κ η h + I h + scale κ • pair η (linear δ Γ)

def Independent (I : Mat n A → A) : Prop :=
  I 0 = 0 ∧ ∀ η h k : Mat n A,
    restored δ Γ κ η h I = restored δ Γ κ (η + k) (h - k) I

def interaction (K : Mat n A) := (-1/2 : ℝ) • pair K (source Γ κ)

theorem completed :
    restored δ Γ κ η h (interaction Γ κ) = scale κ • pair (η+h) (ricci δ Γ) := by
  rw [restored, quadratic, interaction, contraction, free, coupling, split,
    add_pair, pair_add, pair_add, ← smul_add, ← smul_add]
  congr 1
  abel

theorem independent : Independent δ Γ κ (interaction Γ κ) := by
  constructor
  · simp [interaction,pair]
  · intro η h k
    rw [completed,completed,show η + k + (h-k) = η + h by abel]

theorem coupling_forced : ∃! I, Independent δ Γ κ I := by
  refine ⟨interaction Γ κ,independent δ Γ κ,?_⟩
  intro I hI
  funext K
  have p := hI.2 0 K K
  have q := (independent δ Γ κ).2 0 K K
  rw [sub_self,restored,restored,hI.1] at p
  rw [sub_self,restored,restored,(independent δ Γ κ).1] at q
  exact add_left_cancel (add_right_cancel (p.trans q.symm))

theorem action {I : Mat n A → A} (hI : Independent δ Γ κ I)
    (hη : ∀ a, dMat (δ a) η = 0) :
    quadratic δ Γ κ η h + I h + scale κ • boundary δ Γ η =
      scale κ • pair (η+h) (ricci δ Γ) := by
  have e := (coupling_forced δ Γ κ).unique hI (independent δ Γ κ)
  rw [e, ← flat_boundary δ Γ η hη]
  exact completed δ Γ κ η h

end
end FromAxioms.SpinTwoSource
