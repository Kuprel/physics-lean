import math.LocalExperiments
import math.ProductOdds

namespace Theory.LocalExperiments
open Matrix Universal ManyBitPauli ManyTables ManyBits TableLocality RegisterPair PairWigner
open StateAutomorphisms PairGates PairGroup KadisonWigner UnitaryActions ModelOperations
open scoped Kronecker ComplexOrder
noncomputable section

variable {m : ℕ} {i j : Fin m}

variable {F : ℕ → StateCount.System} {n : ℕ} {T : Tables F} {b : Sites F}
  {D : PairFromModel.Changes} {J : Chart} {O : Operations (F (size n)).Space}

/-- On uncorrelated inputs, plug the same two-port device into the
first site and one other. Every unused bit keeps its own input. -/
def LocalUse (T : Tables F) (b : Sites F) (n : ℕ) (D : PairFromModel.Changes)
    (J : Chart) (O : Operations (F (size n)).Space) : Prop :=
  ∀ j : Fin (n+1), ∀ h : 0 ≠ j, ∀ R ∈ D, ∃ g ∈ O.changes,
    ∀ a : Fin (n+1) → BitMat, (∀ k, a k ∈ densities (Fin 2)) →
    ∀ B ∈ densities Index, R (point J (a 0 ⊗ₖ a j)) = point J B →
    ∀ x, matrix T b n x = piKron a → matrix T b n (g x) = place h (others 0 j a) B

theorem first_gates (hl : LocalUse T b n D J O)
    (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (j : Fin (n+1)) (h : 0 ≠ j) (U : Mat) (hu : Uᴴ * U = 1) :
    Implements (⇑(matrix T b n) '' O.states) (changes O (matrix T b n)) (onPair h U) := by
  let C := matrix T b n
  obtain ⟨_,R,hr,he⟩ := hd U hu
  obtain ⟨g,hg,hg'⟩ := hl j h R hr
  let L := C ∘ₗ g ∘ₗ C.leftInverse
  have hL (x) : L (C x) = C (g x) := by
    change C (g (C.leftInverse (C x))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (matrix_injective T b n))]
  refine ⟨L,⟨g,hg,fun x _ => hL x⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  apply product_span _ (matrix_hermitian T b x)
  intro a ha
  have hm := product_mem (ha 0) (ha j)
  have hh : (piKron a).IsHermitian := by
    rw [IsHermitian,piKron_star]
    exact congrArg piKron (funext fun k => (ha k).1.isHermitian.eq)
  obtain ⟨z,hz⟩ := matrix_onto T b hh
  have eq : L (piKron a) = C (g z) := by rw [← hz]; exact hL z
  rw [eq,split_product h,place_conj]
  exact hg' a ha _ (conj_mem hu hm) (he _ hm) z hz
end
end Theory.LocalExperiments
