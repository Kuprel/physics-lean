import math.TableLocality

/-!
# Consistent orientations from three-site experiments

A pair can be read in ordinary coordinates or with the second site
transposed. Prepare a Bell pair with a spectator, exchange two sites in
their own pair chart, and forget the old site. Positivity of the new
pair fixes the relative sign. The hypotheses concern separate triples
only. They do not prescribe any common choice of orientations.
-/
namespace Theory.ChartOrientation
open Matrix Universal PairWigner PairGates StateAutomorphisms UnitaryActions
open scoped ComplexOrder Kronecker
noncomputable section

def mirror (A : Mat) : Mat := Matrix.of fun i j => A (i.1,j.2) (j.1,i.2)

def orient (s : Bool) (A : Mat) : Mat := if s then mirror A else A

def branch (s : Bool) := {A : Mat | orient s A ∈ densities Index}

theorem twice (s : Bool) (A : Mat) : orient s (orient s A) = A := by cases s <;> rfl

theorem compose (s t : Bool) (A : Mat) :
    orient s (orient t A) = orient (s ^^ t) A := by cases s <;> cases t <;> rfl

theorem mirror_product (A B : Q) : mirror (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

open ThreeDimensions TwoBits

theorem expect_mirror (A : Mat) (X Y : Q) :
    expect (mirror A) X Y = expect A X Yᵀ := by
  simp only [expect,trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    mirror,of_apply,kronecker_apply,transpose_apply]
  ac_rfl

theorem reflected_row (A : Mat) (X : Q) :
    (fun i => (expect (mirror A) X (ThreeDimensions.pauli i)).re) =
    aboutPole !![1,0;0,-1] *ᵥ (fun i => (expect A X (ThreeDimensions.pauli i)).re) := by
  have hx : Qubit.σxᵀ = Qubit.σx := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : Qubit.σzᵀ = Qubit.σz := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hy : Qubit.σyᵀ = -Qubit.σy := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σy]
  have hneg (Y : Q) : expect A X (-Y) = -expect A X Y := by
    have hk : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by ext i j; simp
    rw [expect,hk,Matrix.mul_neg,trace_neg]; rfl
  funext j
  simp only [expect_mirror,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  rcases j with u|j
  · cases u; simp [aboutPole,pauli_pole,hz,pauli_zero,pauli_one]
  · fin_cases j <;>
      simp [aboutPole,pauli_zero,pauli_one,hx,hy,hneg]

/-- The matrix mirror is exactly the reflection used in the two branches
of the original Pauli-table reconstruction. -/
theorem bloch_mirror (A : Mat) :
    blochPair (mirror A) = PairStates.mEquiv (blochPair A) := by
  change _ = Turns.localPair 1 (aboutPole !![1,0;0,-1]) (blochPair A)
  simp only [Turns.localPair,LinearMap.coe_mk,AddHom.coe_mk,one_mulVec,one_mul]
  refine Prod.ext ?_ (Prod.ext (reflected_row A 1) ?_)
  · funext i
    simp [blochPair,blochLeft,expect_mirror]
  · ext i j
    simpa only [blochPair,blochCorr,Matrix.mul_apply,transpose_apply,mulVec,dotProduct,mul_comm]
      using congrFun (reflected_row A (ThreeDimensions.pauli i)) j

theorem branch_iff_chart (s : Bool) {A : Mat} (ha : A.IsHermitian) (ht : A.trace = 1) :
    A ∈ branch s ↔ (if s then PairStates.mEquiv (blochPair A) else blochPair A) ∈ qubitPairs := by
  have hm : (mirror A).IsHermitian := by
    ext i j
    exact congrArg (fun B : Mat => B (i.1,j.2) (j.1,i.2)) ha.eq
  have ht' : (mirror A).trace = 1 := ht
  cases s
  · change A.PosSemidef ∧ A.trace = 1 ↔ blochPair A ∈ qubitPairs
    rw [PairPauli.mem_qubitPairs_iff ha ht,and_iff_left ht]
  · change (mirror A).PosSemidef ∧ (mirror A).trace = 1 ↔
      PairStates.mEquiv (blochPair A) ∈ qubitPairs
    rw [← bloch_mirror,PairPauli.mem_qubitPairs_iff hm ht',and_iff_left ht']

def v : Index → ℂ := fun i => if i.1 = i.2 then 1 else 0
def w : Index → ℂ := fun i => if i.1 = i.2 then 0 else if i.1 = 0 then 1 else -1
def bell : Mat := (1/2 : ℝ) • ketbra v v

theorem bell_mem : bell ∈ densities Index := by
  refine ⟨(ketbra_posSemidef v).smul (by norm_num : (0:ℝ) ≤ 1/2),?_⟩
  rw [bell,trace_smul,ketbra_trace]
  norm_num [v,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.real_smul]

theorem mirror_bell : mirror bell ∉ densities Index := by
  intro h
  have hn := (h.1.dotProduct_mulVec_nonneg w).1
  norm_num [mirror,bell,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    ketbra_apply,Complex.real_smul,v,w] at hn

theorem bell_sign {s t : Bool} (h : orient s bell ∈ branch t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (mirror_bell h).elim
  · exact (mirror_bell h).elim
  · rfl

theorem branch_inclusion {s t : Bool} (h : branch s ⊆ branch t) : s = t :=
  bell_sign (h (show orient s bell ∈ branch s by
    change orient s (orient s bell) ∈ densities Index
    rw [twice]; exact bell_mem))

/-- Changing each site's convention separately. A simultaneous reversal
is a full transpose and preserves the density matrices. -/
def calibrate (a b : Bool) (A : Mat) : Mat :=
  if a then (orient (a ^^ b) A)ᵀ else orient (a ^^ b) A

theorem calibrate_product (a b : Bool) (X Y : Q) :
    calibrate a b (X ⊗ₖ Y) = (if a then Xᵀ else X) ⊗ₖ (if b then Yᵀ else Y) := by
  cases a <;> cases b <;> rfl

theorem calibrated {a b : Bool} {A : Mat} :
    calibrate a b A ∈ densities Index ↔ A ∈ branch (a ^^ b) := by
  cases a
  · rfl
  · change (orient (true ^^ b) A)ᵀ ∈ densities Index ↔ orient (true ^^ b) A ∈ densities Index
    exact ⟨fun h => by simpa using trans_mem h,trans_mem⟩

abbrev Triple := Matrix (Index × Fin 2) (Index × Fin 2) ℂ

def firstTwo (W : Triple) : Mat :=
  Matrix.of fun i j => ∑ a, W (i,a) (j,a)

def outerTwo (W : Triple) : Mat :=
  Matrix.of fun i j => ∑ a, W ((i.1,a),i.2) ((j.1,a),j.2)

def swapLast (W : Triple) : Triple :=
  Matrix.of fun i j => W ((i.1.1,i.2),i.1.2) ((j.1.1,j.2),j.1.2)

def readLast (s : Bool) (W : Triple) : Triple :=
  if s then Matrix.of fun i j => W (i.1,j.2) (j.1,i.2) else W

/-- Enter the chart of the last two sites, exchange them, and return
to the original axes. -/
def exchange (s : Bool) (W : Triple) := readLast s (swapLast (readLast s W))

theorem discarded_swap (s : Bool) (W : Triple) :
    outerTwo (exchange s W) = orient s (firstTwo W) := by
  cases s <;> rfl

variable {ι : Type*} {σ : ι → ι → Bool}

/-- One physical set of triples for each ordering (k,i,j). The only
extension of a pair needed here is one Bell state with a spectator. -/
structure Overlap (σ : ι → ι → Bool) (T : ι → ι → ι → Set Triple) : Prop where
  symmetric : ∀ i j, σ i j = σ j i
  prepare : ∀ k i j, k ≠ i → k ≠ j → i ≠ j →
    ∃ W ∈ T k i j, firstTwo W = orient (σ k i) bell
  swap : ∀ k i j, k ≠ i → k ≠ j → i ≠ j → ∀ W ∈ T k i j,
    exchange (σ i j) W ∈ T k i j
  discard : ∀ k i j, k ≠ i → k ≠ j → i ≠ j → ∀ W ∈ T k i j,
    outerTwo W ∈ branch (σ k j)

variable {T : ι → ι → ι → Set Triple}

theorem triangle (h : Overlap σ T) {k i j : ι} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    σ k j = (σ i j ^^ σ k i) := by
  obtain ⟨W,hw,he⟩ := h.prepare k i j hki hkj hij
  have hm := h.discard k i j hki hkj hij _ (h.swap k i j hki hkj hij W hw)
  rw [discarded_swap,he,compose] at hm
  exact (bell_sign hm).symm

def Coherent (σ : ι → ι → Bool) (b : ι → Bool) : Prop :=
  ∀ i j, i ≠ j → σ i j = (b i ^^ b j)

theorem common_axes (h : Overlap σ T) (o : ι) :
    ∃ b, b o = false ∧ Coherent σ b := by
  classical
  refine ⟨fun i => if i = o then false else σ o i, ite_eq_left rfl,?_⟩
  intro i j hij
  by_cases hi : i = o
  · subst i; simp [hij.symm]
  by_cases hj : j = o
  · subst j; simp [hi,h.symmetric i o]
  simp only [ite_eq_right hi,ite_eq_right hj,triangle h (Ne.symm hi) (Ne.symm hj) hij]
  cases σ o i <;> cases σ i j <;> rfl

theorem compatible (h : Overlap σ T) (o : ι) :
    ∃ b : ι → Bool, ∀ i j, i ≠ j → ∀ A : Mat,
      calibrate (b i) (b j) A ∈ densities Index ↔ A ∈ branch (σ i j) := by
  obtain ⟨b,_,hb⟩ := common_axes h o
  exact ⟨b,fun i j hij A => by rw [calibrated,hb i j hij]⟩

/-- Three separately valid pair charts need not admit shared axes.
Choose the reflected branch on all three edges. -/
theorem independent_choices_fail :
    (∀ i j : Fin 3, i ≠ j → (branch true).Nonempty) ∧
    ¬ ∃ b, Coherent (fun _ _ : Fin 3 => true) b := by
  constructor
  · exact fun _ _ _ => ⟨mirror bell,bell_mem⟩
  rintro ⟨b,h⟩
  have h₁ := h 0 1 (by decide)
  have h₂ := h 1 2 (by decide)
  have h₃ := h 0 2 (by decide)
  revert h₁ h₂ h₃
  cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

open TableLocality ManyTables ManyBitPauli RegisterPair

variable {n : ℕ} {F : ℕ → StateCount.System}

/-- Locality is tested on normalized products only. At each pair it
applies in conventions giving that pair its own relative orientation.
There is no common convention in this premise. -/
def PairActions (T : Tables F) (axes : (Fin (n+1) → Bool) → Sites F)
    (σ : Fin (n+1) → Fin (n+1) → Bool) (D : PairFromModel.Changes) (J : Chart)
    (G : Set (Module.End ℝ (F (size n)).Space)) : Prop :=
  ∀ i j : Fin (n+1), ∀ h : i ≠ j, ∀ b, σ i j = (b i ^^ b j) →
    ∀ R ∈ D, ∃ g ∈ G, ∀ A ∈ densities Index, ∀ B ∈ densities Index,
    R (point J A) = point J B → ∀ Y ∈ densities (Rest i j), ∀ x,
      matrix T (axes b) n x = place h Y A → matrix T (axes b) n (g x) = place h Y B

def spectatorMap {i j : Fin (n+1)} (h : i ≠ j) (A : Mat) :
    Spectator i j →ₗ[ℝ] Register (n+1) where
  toFun Y := place h Y A
  map_add' := by
    intro X Y
    change (A ⊗ₖ (X + Y)).submatrix _ _ = _
    rw [kronecker_add]; rfl
  map_smul' := by
    intro c Y
    change (A ⊗ₖ (c • Y)).submatrix _ _ = _
    rw [kronecker_smul]; rfl

/-- Discharge the chart-choice part of register locality. The physical
ability to act with spectators is a separate hypothesis. -/
theorem compatibleCharts_of_overlap
    {σ : Fin (n+1) → Fin (n+1) → Bool} {triples : Fin (n+1) → Fin (n+1) → Fin (n+1) → Set Triple}
    {T : Tables F} {axes : (Fin (n+1) → Bool) → Sites F}
    {D : PairFromModel.Changes} {J : Chart} {G : Set (Module.End ℝ (F (size n)).Space)}
    (ho : Overlap σ triples) (hl : PairActions T axes σ D J G) :
    ∃ b, Coherent σ b ∧ CompatibleCharts T (axes b) n D J G := by
  obtain ⟨b,_,hb⟩ := common_axes ho 0
  refine ⟨b,hb,?_⟩
  intro i j h R hr
  obtain ⟨g,hg,he⟩ := hl i j h b (hb i j h) R hr
  refine ⟨g,hg,fun A ha B hB hr' Y hy x hx => ?_⟩
  let C := matrix T (axes b) n
  let L := C ∘ₗ g ∘ₗ C.leftInverse
  have hL (z) : L (C z) = C (g z) := by
    change C (g (C.leftInverse (C z))) = _
    rw [LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (matrix_injective T (axes b) n))]
  have hnorm (Z) (hz : Z ∈ densities (Rest i j)) :
      L (spectatorMap h A Z) = spectatorMap h B Z := by
    obtain ⟨z,hz'⟩ := matrix_onto T (axes b) (place_hermitian h hz.1.isHermitian ha.1.isHermitian)
    change L (place h Z A) = place h Z B
    rw [← hz',hL]
    exact he A ha B hB hr' Z hz z hz'
  rw [← hL,hx]
  change L (spectatorMap h A Y) = spectatorMap h B Y
  obtain ⟨u,p,hu,rfl⟩ := spectral hy
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg (p k • ·) (hnorm _ (ketbra_mem
    (show star (u k) ⬝ᵥ u k = 1 by rw [hu,ite_eq_left rfl])))

end
end Theory.ChartOrientation
