import FromAxioms.Curvature

/-!
# Completing the first-order spin-two action

With the inverse metric density as variable the free action is h ∂Γ + η ΓΓ.
Its response to changing the background density is exactly the missing cubic
term. Adding this term once gives the complete metric-affine Lagrangian up
to a divergence. These are identities of local densities, before integration.
The choice of the first-order free action and this coupling prescription
are physical inputs.
-/
namespace FromAxioms.FirstOrderAction
open Matrix Curvature
noncomputable section
variable {n : ℕ} {A : Type*} [CommRing A]

abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A
abbrev Conn (n : ℕ) (A : Type*) := Fin n → Mat n A

def pair (H R : Mat n A) := ∑ i, ∑ j, H i j * R i j

theorem add_pair (H B R : Mat n A) : pair (H + B) R = pair H R + pair B R := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_add (H B R : Mat n A) : pair H (B + R) = pair H B + pair H R := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_smul (s : A) (B R : Mat n A) : pair (s • B) R = s * pair B R := by
  simp [pair, Finset.mul_sum, mul_assoc]

theorem pair_comm (H B : Mat n A) : pair H B = pair B H := by
  simp [pair,mul_comm]

variable [Algebra ℝ A] (δ : Fin n → Derivation ℝ A A) (Γ P : Conn n A)

def linear : Mat n A :=
  .of fun b d => ∑ a, (δ a (Γ d a b) - δ d (Γ a a b))

def product : Mat n A :=
  .of fun b d => ∑ a, ((Γ a * P d) a b - (Γ d * P a) a b)

theorem split : ricci δ Γ = linear δ Γ + product Γ Γ := by
  ext b d
  simp only [ricci,curvature,linear,product,of_apply,Matrix.add_apply,Matrix.sub_apply,dMat_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact expansion in a connection increment, including the quadratic remainder. -/
theorem increment :
    ricci δ (Γ + P) = ricci δ Γ + (linear δ P + product Γ P + product P Γ) + product P P := by
  rw [split, split]
  ext b d
  simp only [linear,product,of_apply,Matrix.add_apply,Pi.add_apply,map_add,add_mul,mul_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The trace adjustment converts the Ricci derivative to a divergence. -/
def current (a : Fin n) : Mat n A :=
  .of fun b d => Γ d a b - if a = d then ∑ r, Γ r r b else 0

theorem linear_current : linear δ Γ = ∑ a, dMat (δ a) (current Γ a) := by
  ext b d
  simp only [linear, current, Matrix.sum_apply, of_apply, dMat_apply, map_sub,
    Finset.sum_sub_distrib]
  congr 1
  simp [apply_ite, map_sum]

theorem derivative_pair (D : Derivation ℝ A A) (H R : Mat n A) :
    D (pair H R) = pair (dMat D H) R + pair H (dMat D R) := by
  simp only [pair,map_sum,dMat_apply,Derivation.leibniz,smul_eq_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Algebra ℝ A] in
theorem pair_sum (H : Mat n A) (K : Conn n A) :
    pair H (∑ a, K a) = ∑ a, pair H (K a) := by
  simp only [pair, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => ∑ d, H b d * K a b d)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def boundary (H : Mat n A) := ∑ a, δ a (pair H (current Γ a))

theorem flat_boundary (η : Mat n A) (hη : ∀ a, dMat (δ a) η = 0) :
    pair η (linear δ Γ) = boundary δ Γ η := by
  rw [linear_current, pair_sum]
  unfold boundary
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [derivative_pair,hη]
  simp [pair]

def free (η h : Mat n A) := pair h (linear δ Γ) + pair η (product Γ Γ)

def coupling (h : Mat n A) := pair h (product Γ Γ)

theorem background_response (η h : Mat n A) (t : A) :
    free δ Γ (η + t • h) h = free δ Γ η h + t * coupling Γ h := by
  rw [free,free,coupling,add_pair,pair_smul,add_assoc]

/-- The response is independent of the background, so the process terminates. -/
theorem completion (η h : Mat n A) (hη : ∀ a, dMat (δ a) η = 0) :
    free δ Γ η h + coupling Γ h + boundary δ Γ η = pair (η + h) (ricci δ Γ) := by
  rw [← flat_boundary δ Γ η hη, free,coupling,split,add_pair,pair_add,pair_add]
  ring

theorem metric_action (η h gi : Mat n A) (s : A) (hη : ∀ a, dMat (δ a) η = 0)
    (hd : η + h = s • gi) :
    free δ Γ η h + coupling Γ h + boundary δ Γ η = s * scalar δ Γ gi := by
  rw [completion δ Γ η h hη,hd,pair_smul]
  rfl

end
end FromAxioms.FirstOrderAction

