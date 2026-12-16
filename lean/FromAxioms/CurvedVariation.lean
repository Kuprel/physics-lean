import FromAxioms.MetricJets

/-!
# Ricci and Einstein variations on curved backgrounds

The connection change K is a tensor. In the curvature variation
the two derivatives of K come with four connection terms. Retain
also the inverse and direct metric variations in the two contractions.
-/
namespace FromAxioms.CurvedVariation
noncomputable section
open Curvature Matrix
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
open MetricJets
variable (δ : Fin n → Derivation ℝ A A)


def riemannChange (Γ K : Conn n A) (i j : Fin n) :=
  dMat (δ i) (K j) - dMat (δ j) (K i) +
    (K i * Γ j + Γ i * K j) - (K j * Γ i + Γ j * K i)

def contraction (R : Fin n → Fin n → Mat n A) : Mat n A :=
  fun b d => ∑ a, R a d a b

def ricciChange (g q h : Mat n A) :=
  contraction (riemannChange δ (leviCivita δ g q) (connectionChange δ g q h))

def pairing (q R : Mat n A) := ∑ i, ∑ j, q i j * R i j

def scalarChange (g q h : Mat n A) :=
  pairing (invChange q h) (ricci δ (leviCivita δ g q)) + pairing q (ricciChange δ g q h)

def einsteinChange (g q h : Mat n A) :=
  ricciChange δ g q h -
    (((1/2 : ℝ) • scalarChange δ g q h) • g + ((1/2 : ℝ) • scalar δ (leviCivita δ g q) q) • h)

theorem riemann (Γ K : Conn n A) (i j : Fin n) :
    curvature (jets δ) (bundle Γ K) i j =
      field (curvature δ Γ i j) (riemannChange δ Γ K i j) := by
  simp only [curvature, jets, bundle, derivative, field_sub, field_add, field_mul, riemannChange]

variable (g q h : Mat n A)

theorem ricci_jet :
    ricci (jets δ) (leviCivita (jets δ) (field g h) (field q (invChange q h))) =
      field (ricci δ (leviCivita δ g q)) (ricciChange δ g q h) := by
  rw [connection]
  ext i j <;> simp [ricci, riemann, field, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
    ricciChange, contraction]

theorem scalar_jet :
    scalar (jets δ) (leviCivita (jets δ) (field g h) (field q (invChange q h)))
      (field q (invChange q h)) =
      pair (scalar δ (leviCivita δ g q) q) (scalarChange δ g q h) := by
  unfold Curvature.scalar
  rw [ricci_jet]
  apply TrivSqZeroExt.ext <;> simp [field, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
    scalarChange, pairing, MulOpposite.smul_eq_mul_unop, Finset.sum_add_distrib]
  rw [add_comm]

theorem einstein_jet :
    einstein (jets δ) (leviCivita (jets δ) (field g h) (field q (invChange q h)))
      (field g h) (field q (invChange q h)) =
      field (einstein δ (leviCivita δ g q) g q) (einsteinChange δ g q h) := by
  unfold einstein
  rw [ricci_jet, scalar_jet]
  ext i j <;> simp [einsteinChange, field, MulOpposite.smul_eq_mul_unop]
  rw [add_comm, mul_comm]

/-- In particular these are the first variations for every symmetric
smooth perturbation in a coordinate chart, in any dimension and signature. -/
theorem smooth_variation (G Q H : Mat n (SmoothFn n))
    (hg : Gᵀ = G) (hi : G * Q = 1) (hh : Hᵀ = H) :
    let m := field G H
    let u := field Q (invChange Q H)
    let D := jets (smoothD n)
    let Γ := leviCivita D m u
    Commuting D ∧ mᵀ = m ∧ m * u = 1 ∧
      variation (ricci D Γ) = ricciChange (smoothD n) G Q H ∧
      variation (einstein D Γ m u) = einsteinChange (smoothD n) G Q H := by
  refine ⟨commuting (smoothD_commuting n), ?_, inverse hi H, ?_, ?_⟩
  · rw [field_trans, hg, hh]
  · rw [ricci_jet, var_field]
  · rw [einstein_jet, var_field]

end
end FromAxioms.CurvedVariation
