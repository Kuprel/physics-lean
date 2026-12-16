import FromAxioms.PartOnePremises
import FromAxioms.QuantumTheory

/-!
# Which premises supply the two-bit changes?

pure-state reachability supplies connected motions on the bit. The rotation theorem in
dimension three converts them into the rotations used by the controlled
flip argument. The face extension step is the operational part of the subspace conditions.
-/
namespace FromAxioms.QuantumLinks
open Matrix ThreeDimensions TwoBits Turns PairCenter PartOnePremises Symmetries
open StateAutomorphisms KadisonWigner PairFromModel
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} {c : V} {r : ℝ}
    {T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))}

/-- pure-state reachability and independent local action supply the rotations required to
exchange the two bits and to flip one of them conditionally. -/
theorem control_from_pure_paths (hd : Module.finrank ℝ V = 2 + 1)
    (h1 : FiniteShape S) (h4 : AffineBit.SmoothlyTransitive S)
    (hr : AffineBit.Round S c r T)
    {P : Set (Pair 2)} {G : Set (Pair 2 →ₗ[ℝ] Pair 2)}
    (hn : Nonneg P) (hp : Products P) (hg : ∀ g ∈ G, g '' P = P)
    (hl : ∀ A ∈ bitTurns S hd T, ∀ B ∈ bitTurns S hd T, localPair A B ∈ G)
    (he : SwapCnot.Extends P G) : PairLength.SwapAndCnot G := by
  have hs := SphereThree.rotationsThree_subset (bitGroup_of_pure_paths hd h1 h4 hr)
  exact SwapCnot.swapAndCnot_of_extension hn hp hg (fun A ha B hb =>
    hl A (hs ha) B (hs hb)) he

/-- pure-state reachability for the pair implies the orbit condition used in the pair theorem. -/
def PairPaths (P : Set (Pair 2)) (D : Changes) : Prop :=
  ∀ x ∈ P.extremePoints ℝ, ∀ y ∈ P.extremePoints ℝ,
    ∃ f : unitInterval → Pair 2 ≃ᵃ[ℝ] Pair 2, f 0 = 1 ∧ (∀ t, f t ∈ D) ∧
      (∀ z ∈ P, Continuous fun t => f t z) ∧ f 1 x = y

/-- The four joint outcomes have nonnegative weights summing to four.
Only the double pole attains four for the first outcome. -/
theorem double_pole_extreme {P : Set (Pair 2)} (hn : Nonneg P) (hp : Products P) :
    SwapCnot.prodState (pole 2) (pole 2) ∈ P.extremePoints ℝ := by
  let p := pole 2
  have hu : p ⬝ᵥ p = 1 := pole_dotProduct_pole
  have hv : (-p) ⬝ᵥ (-p) = 1 := by simp [hu]
  have hi (x) (hx : x ∈ P) : weight x p p ≤ 4 := by
    have h1 := hn x hx p (-p) hu hv
    have h2 := hn x hx (-p) p hv hu
    have h3 := hn x hx (-p) (-p) hv hv
    simp only [weight,neg_dotProduct,mulVec_neg,dotProduct_neg] at h1 h2 h3 ⊢
    linarith
  have hz : weight (SwapCnot.prodState p p) p p = 4 := by
    norm_num [SwapCnot.prodState,weight,vecMulVec_mulVec,hu]
  rw [mem_extremePoints_iff_left]
  refine ⟨hp _ hu.le _ hu.le,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,he⟩
  have hm : weight (a • x + b • y) p p = a * weight x p p + b * weight y p p := by
    simp only [weight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      dotProduct_add,dotProduct_smul,Matrix.add_mulVec,Matrix.smul_mulVec,smul_eq_mul]
    linear_combination -hab
  rw [he,hz] at hm
  apply SwapCnot.sure00_unique hn hx
  change weight x p p = 4
  exact (hi x hx).antisymm (by nlinarith [mul_le_mul_of_nonneg_left (hi y hy) hb.le])

theorem reaches_of_paths {P : Set (Pair 2)} {D : Changes} (h4 : PairPaths P D)
    (hn : Nonneg P) (hp : Products P) : Reaches P D := by
  intro w hw
  obtain ⟨f,_,hf,_,he⟩ := h4 _ (double_pole_extreme hn hp) w hw
  exact ⟨f 1,hf 1,he⟩

open scoped Matrix.Norms.Elementwise in
/-- Apply the affine definition of reversibility to the density matrices. -/
theorem reversible_wigner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ ≃ᵃ[ℝ] Matrix ι ι ℂ) (h : f ∈ reversible (densities ι)) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      ((∀ A ∈ densities ι, f A = U * A * Uᴴ) ∨
       (∀ A ∈ densities ι, f A = U * Aᵀ * Uᴴ)) :=
  affine_wigner f.toAffineMap (mem_reversible.mp h)

end
end FromAxioms.QuantumLinks
