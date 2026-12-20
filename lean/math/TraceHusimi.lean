import math.HusimiMoments
import math.TraceMoments

/-!
# Traceless traces as moments in the fermion plane

The density tests ordinary coordinates. On the relative space the
difference from a centered power sum has zero matrix elements. This
follows from the scalar-direction derivative in the matrix Fock space.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock MvPolynomial MeasureTheory
open Real (pi)
open scoped InnerProductSpace

variable {n : ℕ}

theorem center_difference (f : Poly (Entry n)) :
    powerTrace n 1 ∣ f - center n f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [center]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f a hf =>
    have e : powerTrace n 1 ∣ X a - center n (X a) := by
      rw [center, aeval_X, sub_sub_cancel]
      split
      · exact dvd_mul_left _ _
      · exact dvd_zero _
    rw [map_mul, show f * X a - center n f * center n (X a) =
      (f-center n f) * X a + center n f * (X a-center n (X a)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right e _)

variable [NeZero n]

theorem center_overlap {f : Poly (Entry n)} (hf : f ∈ singlets n) (g p : Poly (Entry n)) :
    ⟪embed f,embed (p * g)⟫_ℂ = ⟪embed f,embed (center n p * g)⟫_ℂ := by
  obtain ⟨q,e⟩ := center_difference p
  rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, ← sub_mul, e, mul_assoc,
    ← inner_conj_symm, linear_pair, scalarD_zero hf, map_zero, inner_zero_right, map_zero]

theorem ordinary_overlap {p q : Poly (Fin n)} (hp : p ∈ relative n) (hq : q ∈ relative n)
    (k : ℕ) :
    ⟪embed p,embed ((∑ i, X i^k) * q)⟫_ℂ =
      ⟪embed p,embed (particlePower n k * q)⟫_ℂ := by
  obtain ⟨f,⟨hf,rfl⟩,_⟩ := relative_iff.mp hp
  obtain ⟨g,⟨hg,rfl⟩,_⟩ := relative_iff.mp hq
  change ⟪embed (radial f),embed (psum (Fin n) ℂ k * radial g)⟫_ℂ = _
  rw [← restrict_trace, ← restrict_power, ← radial_mul, ← radial_mul,
    radial_inner (singlet_invariant hf) ((class_trace n k).invariant.mul (singlet_invariant hg)),
    radial_inner (singlet_invariant hf) ((singlet_invariant (power_mem _)).mul (singlet_invariant hg)),
    center_overlap hf g (powerTrace n k)]
  rfl

/-- The normalization agrees with the filled state used in the
independently completed fermion space. -/
def orbital (p : relative n) : Poly (Fin n) := unitFactor n • p.val

omit [NeZero n] in
theorem orbital_mem (p : relative n) : orbital p ∈ relative n :=
  (relative n).smul_mem _ p.property

omit [NeZero n] in
theorem orbital_embed (p : relative n) : embed (orbital p) = (particleVector n p).val := by
  rw [orbital, map_smul]
  rfl

theorem centered_moment (p q : relative n) (k : ℕ) :
    (∫ z : ℂ, z^k * Husimi.symbol (orbital p) (orbital q) z) =
      (pi:ℂ) * ⟪embed (orbital p),embed (particlePower n k * orbital q)⟫_ℂ := by
  rw [Husimi.moment, ordinary_overlap (orbital_mem p) (orbital_mem q)]

/-- The transition density between two independently generated
fermionic words, with no matrix observable in the definition. -/
def transition (l r : List (Letter n)) :=
  Husimi.symbol (orbital ⟨particleWord l, particleWord_mem l⟩)
    (orbital ⟨particleWord r, particleWord_mem r⟩)

theorem transition_trace (l r : List (Letter n)) (i : Fin (n-1)) :
    (∫ z : ℂ, z ^ (i.val+2) * transition l r z) =
      (pi:ℂ) * ⟪matrixState l, matrixState ((i,true)::r)⟫_ℂ := by
  unfold transition
  rw [centered_moment, ← (unitary n).inner_map_map, match_word, match_word, orbital,
    orbital, mul_smul_comm, map_smul, map_smul]
  rfl

theorem transition_mass (l r : List (Letter n)) :
    (∫ z, transition l r z) = (pi:ℂ) * n * ⟪matrixState l, matrixState r⟫_ℂ := by
  unfold transition
  rw [Husimi.mass_pair, Fintype.card_fin, ← (unitary n).inner_map_map, match_word, match_word,
    orbital_embed, orbital_embed]
  rfl

end
end Theory.MatrixOscillator
