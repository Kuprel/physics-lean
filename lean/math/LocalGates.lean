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
def LocalUseAt (T : Tables F) (b : Sites F) (n : ℕ) (D : PairFromModel.Changes)
    (J : Chart) (O : Operations (F (size n)).Space) (j : Fin (n+1)) (h : 0 ≠ j) : Prop :=
  ∀ R ∈ D, ∃ g ∈ O.changes,
    ∀ a : Fin (n+1) → BitMat, (∀ k, a k ∈ densities (Fin 2)) →
    ∀ B ∈ densities Index, R (point J (a 0 ⊗ₖ a j)) = point J B →
    ∀ x, matrix T b n x = piKron a → matrix T b n (g x) = place h (others 0 j a) B

/-- The same specification for every partner of site zero. -/
def LocalUse (T : Tables F) (b : Sites F) (n : ℕ) (D : PairFromModel.Changes)
    (J : Chart) (O : Operations (F (size n)).Space) : Prop :=
  ∀ j, ∀ h : 0 ≠ j, LocalUseAt T b n D J O j h

/-- For one fixed width only the selected unitary actions are required,
and only on products of pure single-site preparations. -/
def PurePairUse (T : Tables F) (b : Sites F) (n : ℕ) (O : Operations (F (size n)).Space) : Prop :=
  ∀ j : Fin (n+1), ∀ h : 0 ≠ j, ∀ U : Mat, Uᴴ * U = 1 → ∃ g ∈ O.changes,
    ∀ v : Fin (n+1) → (Fin 2 → ℂ), (∀ i, star (v i) ⬝ᵥ v i = 1) →
    let a := fun i => ketbra (v i) (v i)
    ∀ x, matrix T b n x = piKron a →
      matrix T b n (g x) = place h (others 0 j a) (conjN U (a 0 ⊗ₖ a j))

theorem LocalUse.pure_pairs (hl : LocalUse T b n D J O)
    (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J) : PurePairUse T b n O := by
  intro j h U hu
  obtain ⟨_,R,hr,he⟩ := hd U hu
  obtain ⟨g,hg,act⟩ := hl j h R hr
  refine ⟨g,hg,fun v hv => ?_⟩
  let a := fun i => ketbra (v i) (v i)
  have ha : ∀ i, a i ∈ densities (Fin 2) := fun i => ketbra_mem (hv i)
  have hm := product_mem (ha 0) (ha j)
  exact act a ha _ (conj_mem hu hm) (he _ hm)

/-- Pure product probes determine the implemented conjugation on all
weighted inputs, regardless of which states the laboratory prepares. -/
theorem PurePairUse.action (hl : PurePairUse T b n O)
    (j : Fin (n+1)) (h : 0 ≠ j) (U : Mat) (hu : Uᴴ * U = 1) :
    ∃ g ∈ O.changes, ∀ x, matrix T b n (g x) = conjN (onPair h U) (matrix T b n x) := by
  let C := matrix T b n
  obtain ⟨g,hg,act⟩ := hl j h U hu
  let L := C ∘ₗ g ∘ₗ C.leftInverse
  have hL (x) : L (C x) = C (g x) := by
    change C (g (C.leftInverse (C x))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (matrix_injective T b n))]
  refine ⟨g,hg,fun x => ?_⟩
  rw [← hL x]
  apply pure_product_span _ (matrix_hermitian T b x)
  intro v hv
  let a := fun i => ketbra (v i) (v i)
  have ha : ∀ i, a i ∈ densities (Fin 2) := fun i => ketbra_mem (hv i)
  have hh : (piKron a).IsHermitian := by
    rw [IsHermitian,piKron_star]
    exact congrArg piKron (funext fun k => (ha k).1.isHermitian.eq)
  obtain ⟨z,hz⟩ := matrix_onto T b hh
  have eq : L (piKron a) = C (g z) := by rw [← hz]; exact hL z
  rw [eq,split_product h,place_conj]
  exact act v hv z hz

theorem PurePairUse.first_gates (hl : PurePairUse T b n O)
    (j : Fin (n+1)) (h : 0 ≠ j) (U : Mat) (hu : Uᴴ * U = 1) :
    Implements (⇑(matrix T b n) '' O.states) (changes O (matrix T b n)) (onPair h U) := by
  obtain ⟨g,hg,act⟩ := hl.action j h U hu
  exact ⟨conjN (onPair h U),⟨g,hg,fun x _ => (act x).symm⟩,fun _ _ => rfl⟩

/-- If each request is unitary, the product rule follows from its
rank-one tests. The same operation works for every mixed product. -/
theorem PurePairUse.local_use (hl : PurePairUse T b n O)
    (unitary : ∀ R ∈ D, ∃ U : Mat, Uᴴ * U = 1 ∧ Runs J R (conjN U)) :
    LocalUse T b n D J O := by
  intro j h R hr
  obtain ⟨U,hu,run⟩ := unitary R hr
  obtain ⟨g,hg,act⟩ := hl.action j h U hu
  refine ⟨g,hg,fun a ha B hb e x hx => ?_⟩
  have hp := product_mem (ha 0) (ha j)
  have he : conjN U (a 0 ⊗ₖ a j) = B :=
    point_inj (conj_mem hu hp) hb ((run _ hp).symm.trans e)
  rw [act,hx,split_product h,place_conj,he]

theorem local_use_iff_pure (exactPair : PairGroup.Exact D J) :
    LocalUse T b n D J O ↔ PurePairUse T b n O :=
  ⟨fun h => h.pure_pairs exactPair.1,fun h => h.local_use exactPair.2⟩

theorem first_gates (hl : LocalUse T b n D J O)
    (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (j : Fin (n+1)) (h : 0 ≠ j) (U : Mat) (hu : Uᴴ * U = 1) :
    Implements (⇑(matrix T b n) '' O.states) (changes O (matrix T b n)) (onPair h U) :=
  (hl.pure_pairs hd).first_gates j h U hu
end
end Theory.LocalExperiments
