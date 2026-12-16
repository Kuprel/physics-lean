import FromAxioms.Curvature

/-!
# First-order changes of a curved metric

Represent a field and its first variation by f + εu with ε² = 0.
Spatial derivatives act on both coefficients. This computes the first
variation for arbitrary smooth fields, including perturbations that do
not solve a field equation.
-/

namespace FromAxioms.MetricJets
noncomputable section
open Curvature Matrix
variable {A : Type*} [CommRing A] {n : ℕ}

open TrivSqZeroExt

abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A
abbrev Conn (n : ℕ) (A : Type*) := Fin n → Mat n A
abbrev Jet (A : Type*) := TrivSqZeroExt A A

def pair (x y : A) : Jet A := inl x + inr y

@[simp] theorem base (x y : A) : (pair x y).fst = x := by simp [pair]
@[simp] theorem tangent (x y : A) : (pair x y).snd = y := by simp [pair]

variable [Algebra ℝ A]

def liftLin (D : Derivation ℝ A A) : Jet A →ₗ[ℝ] Jet A where
  toFun x := pair (D x.fst) (D x.snd)
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_smul' c x := by apply TrivSqZeroExt.ext <;> simp

def lift (D : Derivation ℝ A A) : Derivation ℝ (Jet A) (Jet A) :=
  Derivation.mk' (liftLin D) (by
    intro x y
    apply TrivSqZeroExt.ext <;>
      simp [liftLin, Derivation.leibniz, MulOpposite.smul_eq_mul_unop]
    ring)

def jets (δ : Fin n → Derivation ℝ A A) := fun i => lift (δ i)

theorem commuting {δ : Fin n → Derivation ℝ A A} (hc : Commuting δ) :
    Commuting (jets δ) := by
  intro i j x
  change pair (δ i (pair (δ j x.fst) (δ j x.snd)).fst) (δ i (pair (δ j x.fst) (δ j x.snd)).snd) =
    pair (δ j (pair (δ i x.fst) (δ i x.snd)).fst) (δ j (pair (δ i x.fst) (δ i x.snd)).snd)
  simp only [base, tangent, hc i j]

section Operations
omit [Algebra ℝ A]

def field (g h : Mat n A) : Mat n (Jet A) := fun a b => pair (g a b) (h a b)

def variation (M : Mat n (Jet A)) : Mat n A := fun i j => (M i j).snd

theorem var_field (g h : Mat n A) : variation (field g h) = h := by
  ext i j
  exact tangent _ _

theorem field_add (g h j k : Mat n A) :
    field g h + field j k = field (g+j) (h+k) := by
  ext i j <;> simp [field]

theorem field_sub (g h j k : Mat n A) :
    field g h - field j k = field (g-j) (h-k) := by
  ext i j <;> simp [field]

theorem field_mul (g h j k : Mat n A) :
    field g h * field j k = field (g*j) (h*j + g*k) := by
  ext i l <;> simp [field, Matrix.mul_apply, fst_sum, snd_sum, MulOpposite.smul_eq_mul_unop, Finset.sum_add_distrib]
  rw [add_comm]

theorem field_trans (g h : Mat n A) : (field g h)ᵀ = field gᵀ hᵀ := rfl

def invChange (q h : Mat n A) := -(q * h * q)

theorem inverse {g q : Mat n A} (hi : g * q = 1) (h : Mat n A) :
    field g h * field q (invChange q h) = 1 := by
  rw [field_mul, hi, invChange, mul_neg, ← mul_assoc, ← mul_assoc, hi, one_mul, add_neg_cancel]
  ext i j <;> simp [field, Matrix.one_apply] <;> split_ifs <;> simp

end Operations

theorem derivative (D : Derivation ℝ A A) (g h : Mat n A) :
    dMat (lift D) (field g h) = field (dMat D g) (dMat D h) := by
  refine Matrix.ext fun i j => ?_
  change pair (D (pair (g i j) (h i j)).fst) (D (pair (g i j) (h i j)).snd) = _
  rw [base, tangent]
  rfl

@[simp] theorem lift_pair (D : Derivation ℝ A A) (x y : A) :
    lift D (pair x y) = pair (D x) (D y) := by
  change pair (D (pair x y).fst) (D (pair x y).snd) = _
  rw [base, tangent]

variable (δ : Fin n → Derivation ℝ A A)

def bundle (Γ K : Conn n A) : Conn n (Jet A) := fun i => field (Γ i) (K i)

/-- Differentiate both the inverse metric and the derivatives of the
metric in Christoffel's formula. -/
def connectionChange (g q h : Mat n A) : Conn n A :=
  leviCivita δ g (invChange q h) + leviCivita δ h q

theorem connection (g q h : Mat n A) :
    leviCivita (jets δ) (field g h) (field q (invChange q h)) =
    bundle (leviCivita δ g q) (connectionChange δ g q h) := by
  funext i
  ext a b <;> simp [leviCivita, connectionChange, bundle, field, jets, fst_sum, snd_sum,
    MulOpposite.smul_eq_mul_unop, Finset.sum_add_distrib, smul_add]
  rw [add_comm]

/-- Uniqueness also holds after linearization. This lets us recognize
the variation produced by an infinitesimal change of chart. -/
theorem determined {g q h : Mat n A} {Γ K : Conn n A} (hg : gᵀ = g) (hi : g * q = 1)
    (hh : hᵀ = h) (ht : TorsionFree Γ) (hc : Compatible δ Γ g)
    (ht' : TorsionFree K)
    (hc' : ∀ i, dMat (δ i) h = (K i)ᵀ * g + (Γ i)ᵀ * h + (h * Γ i + g * K i)) :
    connectionChange δ g q h = K := by
  have sym : (field g h)ᵀ = field g h := by rw [field_trans, hg, hh]
  have tf : TorsionFree (bundle Γ K) := by
    intro i a b
    simp only [bundle, field, ht i a b, ht' i a b]
  have co : Compatible (jets δ) (bundle Γ K) (field g h) := by
    intro i
    simp only [jets, bundle, derivative, field_trans, field_mul, field_add, hc i, hc' i]
  funext i
  have he := leviCivita_unique _ _ _ _ sym (inverse hi h) tf co i
  rw [connection] at he
  simpa only [bundle, var_field] using congrArg variation he.symm

end
end FromAxioms.MetricJets
