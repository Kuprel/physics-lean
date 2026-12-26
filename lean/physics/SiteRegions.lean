import physics.SurprisalTails

/-!
# Regions of a finite system of sites

Each site has its own finite set of levels. An operator on a region acts on the whole
system by the identity elsewhere. The state of a region is the partial trace of the
state of the system, and its entropy is the region entropy.

Adapted from QICLean, Apache License 2.0. See `licenses/NOTICE` for the source files and the changes.
-/

section

namespace Theory.Sites

variable {V : Type*}

/-- Configurations of a system of sites with basis types `X`: the index type of the standard
basis of `⊗_v ℂ^{X v}`. -/
abbrev Config (X : V → Type*) := (v : V) → X v

/-- Configurations of a region `D`. -/
abbrev RegionConfig (X : V → Type*) (D : Finset V) := (v : {v // v ∈ D}) → X v

/-- Configurations of the sites outside a region `D`. -/
abbrev ComplConfig (X : V → Type*) (D : Finset V) := (v : {v // v ∉ D}) → X v

variable [DecidableEq V]

/-- The cut of a configuration into its parts on a region `D` and outside it. -/
abbrev cutEquiv (X : V → Type*) (D : Finset V) :
    Config X ≃ RegionConfig X D × ComplConfig X D :=
  Equiv.piEquivPiSubtypeProd (· ∈ D) X

section RegionUnion

variable {β : V → Type*}

/-- Configurations of a disjoint union of regions are pairs of configurations. -/
def regionUnionEquiv {X T : Finset V} (hXT : Disjoint X T) :
    RegionConfig β (X ∪ T) ≃ RegionConfig β X × RegionConfig β T where
  toFun σ := (fun v ↦ σ ⟨v.1, Finset.mem_union_left T v.2⟩,
    fun v ↦ σ ⟨v.1, Finset.mem_union_right X v.2⟩)
  invFun p v := if h : v.1 ∈ X then p.1 ⟨v.1, h⟩ else
    p.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left h⟩
  left_inv σ := by
    funext v
    by_cases h : v.1 ∈ X <;> simp [h]
  right_inv p := by
    ext v
    · simp [v.2]
    · have : v.1 ∉ X := fun hv ↦ Finset.disjoint_left.mp hXT hv v.2
      simp [this]

@[simp] theorem regionUnionEquiv_apply_fst {X T : Finset V} (hXT : Disjoint X T)
    (σ : RegionConfig β (X ∪ T)) (v : {v // v ∈ X}) :
    (regionUnionEquiv hXT σ).1 v = σ ⟨v.1, Finset.mem_union_left T v.2⟩ := rfl

@[simp] theorem regionUnionEquiv_apply_snd {X T : Finset V} (hXT : Disjoint X T)
    (σ : RegionConfig β (X ∪ T)) (v : {v // v ∈ T}) :
    (regionUnionEquiv hXT σ).2 v = σ ⟨v.1, Finset.mem_union_right X v.2⟩ := rfl

end RegionUnion

variable {X : V → Type*} {D : Finset V}

/-- At a site of `D`, the configuration glued from `x` on `D` and `y` outside `D` takes the
value of `x`. -/
theorem cutEquiv_symm_apply_mem (x : RegionConfig X D) (y : ComplConfig X D) {v : V}
    (hv : v ∈ D) : (cutEquiv X D).symm (x, y) v = x ⟨v, hv⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hv]

/-- At a site outside `D`, the configuration glued from `x` on `D` and `y` outside `D` takes
the value of `y`. -/
theorem cutEquiv_symm_apply_not_mem (x : RegionConfig X D) (y : ComplConfig X D) {v : V}
    (hv : v ∉ D) : (cutEquiv X D).symm (x, y) v = y ⟨v, hv⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hv]

/-- Two configurations have the same part outside `D` exactly when they agree outside `D`. -/
theorem cutEquiv_snd_eq_iff {σ τ : Config X} :
    (cutEquiv X D σ).2 = (cutEquiv X D τ).2 ↔ ∀ v ∉ D, σ v = τ v :=
  ⟨fun h v hv ↦ congrFun h ⟨v, hv⟩, fun h ↦ funext fun v ↦ h v.1 v.2⟩

section Compl

variable [Fintype V]

variable (X D) in
/-- Configurations outside `D` are configurations of the complement region `Dᶜ`. -/
def complementEquiv : ComplConfig X D ≃ RegionConfig X Dᶜ where
  toFun x v := x ⟨v, Finset.mem_compl.mp v.property⟩
  invFun x v := x ⟨v, Finset.mem_compl.mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Compl

end Theory.Sites

end

section

namespace Theory.Sites

variable {V ι : Type*} [Fintype ι]

/-- The terms whose support meets both sides of the cut at `B`: the indices `i` such that
`D i` contains a site of `B` and a site outside `B`.
Area-law manuscript, Lemma 3.1, `02-initial.tex`, lines 47–48. -/
noncomputable def crossingTerms (D : ι → Finset V) (B : Finset V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ (∃ v ∈ D i, v ∈ B) ∧ ∃ v ∈ D i, v ∉ B

variable {D : ι → Finset V} {B : Finset V} {i : ι}

end Theory.Sites

namespace Theory.Buffer

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

section Budget

variable {ι : Type*} [Fintype ι]

/-- The dimension `d_i = ∏_{v ∈ D_i} dim 𝓗_v` of a designated support.
Area-law manuscript, Lemma 3.1, `02-initial.tex`, line 51. -/
def supportDim (n : V → ℕ) (D : Finset V) : ℕ := ∏ v ∈ D, n v

omit [Fintype V] [DecidableEq V] in
/-- The **cut budget** `ℬ_B = 1 + ∑_{i ∈ I×} log² (e d_i)` of a family of supports `D` at the
region `B`. The sum runs over the supports crossing `B`, and `d_i = ∏_{v ∈ D_i} n_v` is the
dimension of the `i`th support for the local dimensions `n`. It is the parameter
`Theory.Buffer.cutLogBudget` of the marginal tail bound at the crossing terms; a chain, a lattice
domain or any family of designated supports gives its budget by choosing `D`.
Area-law manuscript, Lemma 3.1, `02-initial.tex`, lines 47–55. -/
noncomputable abbrev _root_.Theory.Sites.cutLogBudget (D : ι → Finset V) (n : V → ℕ)
    (B : Finset V) : ℝ :=
  Theory.Buffer.cutLogBudget (Theory.Sites.crossingTerms D B) (supportDim n ∘ D)

omit [Fintype V] [DecidableEq V] in
/-- **The cut budget grows linearly with the number of crossing supports.** If every crossing
support has dimension at most `d`, then `ℬ_B ≤ 1 + |I×| log² (e d)`. -/
theorem _root_.Theory.Sites.cutLogBudget_le {D : ι → Finset V} {n : V → ℕ} {B : Finset V}
    {d : ℝ} (hdim : ∀ i ∈ Theory.Sites.crossingTerms D B, (supportDim n (D i) : ℝ) ≤ d) :
    Theory.Sites.cutLogBudget D n B ≤
      1 + (Theory.Sites.crossingTerms D B).card * Real.log (Real.exp 1 * d) ^ 2 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hterm : ∀ i ∈ Theory.Sites.crossingTerms D B,
      Real.log (Real.exp 1 * ((supportDim n ∘ D) i : ℝ)) ^ 2 ≤
        Real.log (Real.exp 1 * d) ^ 2 := by
    intro i hi
    rcases Nat.eq_zero_or_pos (supportDim n (D i)) with h0 | hpos
    · have h0' : ((supportDim n ∘ D) i : ℝ) = 0 := by simp [h0]
      rw [h0', mul_zero, Real.log_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have h1 : (1 : ℝ) ≤ supportDim n (D i) := by exact_mod_cast hpos
      have hl : 0 ≤ Real.log (Real.exp 1 * supportDim n (D i)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le he h1)
      exact pow_le_pow_left₀ hl (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (hdim i hi) (Real.exp_pos 1).le)) 2
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  change 1 + _ ≤ _
  linarith

end Budget

end Theory.Buffer

end

section

section Support

open Matrix

namespace Theory.Sites

variable {V : Type*} {X : V → Type*}

/-- The condition on matrix entries that defines `Theory.Sites.supportedOperators`: the entries of
`A` vanish between configurations that differ outside `D`, and otherwise do not depend on the
common values outside `D`.

This is the carrier of the subalgebra; statements use `A ∈ supportedOperators X D`.
Area-law manuscript, Lemma 3.1, `02-initial.tex`, line 39: designated supports. -/
def IsSupportedOn (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) : Prop :=
  (∀ σ τ : Config X, (∃ v ∉ D, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ' : Config X, (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) →
      (∀ v ∉ D, σ v = τ v) → (∀ v ∉ D, σ' v = τ' v) → A σ τ = A σ' τ'

/-- Entries of an operator supported on `D` agree whenever the configurations agree on `D` and
have the same coincidence pattern outside it. -/
theorem IsSupportedOn.apply_eq {A : Matrix (Config X) (Config X) ℂ} {D : Finset V}
    (hA : IsSupportedOn A D) {σ τ σ' τ' : Config X} (h1 : ∀ v ∈ D, σ v = σ' v)
    (h2 : ∀ v ∈ D, τ v = τ' v) (h3 : ∀ v ∉ D, (σ v = τ v ↔ σ' v = τ' v)) :
    A σ τ = A σ' τ' := by
  by_cases h : ∃ v ∉ D, σ v ≠ τ v
  · obtain ⟨v, hv, hne⟩ := h
    rw [hA.1 σ τ ⟨v, hv, hne⟩, hA.1 σ' τ' ⟨v, hv, fun h' ↦ hne ((h3 v hv).mpr h')⟩]
  · push Not at h
    exact hA.2 σ τ σ' τ' h1 h2 h (fun v hv ↦ (h3 v hv).mp (h v hv))

/-- Support on a region implies support on every larger region. -/
theorem IsSupportedOn.mono {A : Matrix (Config X) (Config X) ℂ} {D D' : Finset V}
    (hA : IsSupportedOn A D) (h : D ⊆ D') : IsSupportedOn A D' := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ hA.1 σ τ ⟨v, fun hvD ↦ hv (h hvD), hne⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  refine hA.apply_eq (fun v hv ↦ h1 v (h hv)) (fun v hv ↦ h2 v (h hv)) fun v hv ↦ ?_
  by_cases hv' : v ∈ D'
  · rw [h1 v hv', h2 v hv']
  · exact ⟨fun _ ↦ h4 v hv', fun _ ↦ h3 v hv'⟩

section Carrier

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {A B : Matrix (Config X) (Config X) ℂ}

omit [DecidableEq V] [∀ v, Fintype (X v)] in
private theorem isSupportedOn_one (D : Finset V) :
    IsSupportedOn (1 : Matrix (Config X) (Config X) ℂ) D := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ ↦ one_apply_ne fun h ↦ hne (congrFun h v),
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  have h : σ = τ ↔ σ' = τ' := by
    refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
    · by_cases hv : v ∈ D
      · rw [← h1 v hv, ← h2 v hv, h]
      · exact h4 v hv
    · by_cases hv : v ∈ D
      · rw [h1 v hv, h2 v hv, h]
      · exact h3 v hv
  simp only [Matrix.one_apply, h]

omit [∀ v, DecidableEq (X v)] in
/-- Only the intermediate configurations that agree with `σ` outside `D` contribute to an
entry of `A * B`; they are the configurations of `D`, glued to the part of `σ` outside `D`. -/
private theorem IsSupportedOn.mul_apply (hA : IsSupportedOn A D) (σ τ : Config X) :
    (A * B) σ τ = ∑ a : RegionConfig X D,
      A σ ((cutEquiv X D).symm (a, (cutEquiv X D σ).2)) *
        B ((cutEquiv X D).symm (a, (cutEquiv X D σ).2)) τ := by
  rw [Matrix.mul_apply, ← (cutEquiv X D).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_eq_single _ (fun y _ hy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  rw [hA.1 _ _ ⟨v.val, v.property, ?_⟩, zero_mul]
  rw [cutEquiv_symm_apply_not_mem _ _ v.property]
  exact fun h ↦ hv h.symm

omit [∀ v, DecidableEq (X v)] in
theorem IsSupportedOn.mul (hA : IsSupportedOn A D) (hB : IsSupportedOn B D) :
    IsSupportedOn (A * B) D := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : σ v = ρ v
    · rw [hB.1 ρ τ ⟨v, hv, fun h ↦ hne (hρ.trans h)⟩, mul_zero]
    · rw [hA.1 σ ρ ⟨v, hv, hρ⟩, zero_mul]
  · rw [hA.mul_apply, hA.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : ∀ (ρ : Config X) (v) (hv : v ∈ D),
        (cutEquiv X D).symm (a, (cutEquiv X D ρ).2) v = a ⟨v, hv⟩ :=
      fun ρ v hv ↦ cutEquiv_symm_apply_mem _ _ hv
    have hnot : ∀ (ρ : Config X) (v) (_ : v ∉ D),
        (cutEquiv X D).symm (a, (cutEquiv X D ρ).2) v = ρ v :=
      fun ρ v hv ↦ cutEquiv_symm_apply_not_mem _ _ hv
    rw [hA.2 σ _ σ' _ h1 (fun v hv ↦ by rw [hmem σ v hv, hmem σ' v hv])
        (fun v hv ↦ (hnot σ v hv).symm) (fun v hv ↦ (hnot σ' v hv).symm),
      hB.2 _ τ _ τ' (fun v hv ↦ by rw [hmem σ v hv, hmem σ' v hv]) h2
        (fun v hv ↦ (hnot σ v hv).trans (h3 v hv)) (fun v hv ↦ (hnot σ' v hv).trans (h4 v hv))]

end Carrier

/-- The operators supported on the region `D`, as a unital `*`-subalgebra of the matrix
algebra of the system: the operators that act as the identity on the sites outside `D`. -/
def supportedOperators [Fintype V] [DecidableEq V] (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (D : Finset V) :
    StarSubalgebra ℂ (Matrix (Config X) (Config X) ℂ) where
  carrier := {A | IsSupportedOn A D}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  add_mem' {A B} hA hB := by
    refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · rw [Matrix.add_apply, hA.1 σ τ h, hB.1 σ τ h, add_zero]
    · rw [Matrix.add_apply, Matrix.add_apply, hA.2 σ τ σ' τ' h1 h2 h3 h4,
        hB.2 σ τ σ' τ' h1 h2 h3 h4]
  one_mem' := isSupportedOn_one D
  mul_mem' hA hB := hA.mul hB
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · rw [Matrix.smul_apply, (isSupportedOn_one D).1 σ τ h, smul_zero]
    · rw [Matrix.smul_apply, Matrix.smul_apply, (isSupportedOn_one D).2 σ τ σ' τ' h1 h2 h3 h4]
  star_mem' {A} hA := by
    refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · rw [star_apply, hA.1 τ σ ⟨v, hv, Ne.symm hne⟩, star_zero]
    · rw [star_apply, star_apply,
        hA.2 τ σ τ' σ' h2 h1 (fun v hv ↦ (h3 v hv).symm) (fun v hv ↦ (h4 v hv).symm)]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D D' : Finset V} {A : Matrix (Config X) (Config X) ℂ}

/-- The entry of a supported operator between configurations that differ outside its region
vanishes. -/
theorem apply_eq_zero_of_mem_supportedOperators (hA : A ∈ supportedOperators X D)
    {σ τ : Config X} {v : V} (hv : v ∉ D) (hne : σ v ≠ τ v) : A σ τ = 0 :=
  hA.1 σ τ ⟨v, hv, hne⟩

/-- The subalgebra of supported operators grows with the region. -/
theorem supportedOperators_mono (h : D ⊆ D') :
    supportedOperators X D ≤ supportedOperators X D' :=
  fun _ hA ↦ IsSupportedOn.mono hA h

/-- An entry of a product of operators supported on disjoint regions `D` and `D'` is a single
product of entries, through the configuration equal to the column configuration on `D` and to
the row configuration elsewhere. -/
theorem mul_apply_of_mem_supportedOperators_of_disjoint {B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (hB : B ∈ supportedOperators X D') (h : Disjoint D D')
    (σ τ : Config X) :
    (A * B) σ τ = A σ (fun v ↦ if v ∈ D then τ v else σ v) *
      B (fun v ↦ if v ∈ D then τ v else σ v) τ := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single _ (fun ρ _ hρ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hρ
  by_cases hvD : v ∈ D
  · rw [ite_eq_left hvD] at hv
    rw [apply_eq_zero_of_mem_supportedOperators hB (Finset.disjoint_left.mp h hvD) hv, mul_zero]
  · rw [ite_eq_right hvD] at hv
    rw [apply_eq_zero_of_mem_supportedOperators hA hvD (Ne.symm hv), zero_mul]

/-- Operators supported on disjoint regions commute. -/
theorem commute_of_mem_supportedOperators_of_disjoint {B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (hB : B ∈ supportedOperators X D') (h : Disjoint D D') :
    Commute A B := by
  ext σ τ
  by_cases hστ : ∃ v ∉ D ∪ D', σ v ≠ τ v
  · -- Both products are supported on `D ∪ D'`.
    obtain ⟨v, hv, hne⟩ := hστ
    have hA' : A ∈ supportedOperators X (D ∪ D') :=
      supportedOperators_mono Finset.subset_union_left hA
    have hB' : B ∈ supportedOperators X (D ∪ D') :=
      supportedOperators_mono Finset.subset_union_right hB
    rw [apply_eq_zero_of_mem_supportedOperators (mul_mem hA' hB') hv hne,
      apply_eq_zero_of_mem_supportedOperators (mul_mem hB' hA') hv hne]
  · push Not at hστ
    have hD' : ∀ v ∈ D, v ∉ D' := fun v hv ↦ Finset.disjoint_left.mp h hv
    have hD : ∀ v ∈ D', v ∉ D := fun v hv ↦ Finset.disjoint_right.mp h hv
    rw [mul_apply_of_mem_supportedOperators_of_disjoint hA hB h,
      mul_apply_of_mem_supportedOperators_of_disjoint hB hA h.symm, mul_comm]
    congr 1
    · refine IsSupportedOn.apply_eq hB (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        fun v hv ↦ ?_
      · rw [ite_eq_right (hD v hv)]
      · rw [ite_eq_left hv]
      · by_cases hvD : v ∈ D
        · simp [hvD, hv]
        · simp [hvD, hv, hστ v (by simp [hvD, hv])]
    · refine IsSupportedOn.apply_eq hA (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        fun v hv ↦ ?_
      · rw [ite_eq_right (hD' v hv)]
      · rw [ite_eq_left hv]
      · by_cases hvD' : v ∈ D'
        · simp [hvD', hv]
        · simp [hvD', hv, hστ v (by simp [hvD', hv])]

/-- An operator in the coordinates of the cut along `D`: its matrix indexed by pairs of a
configuration of `D` and one of the other sites. -/
noncomputable abbrev cutOperator (D : Finset V) (A : Matrix (Config X) (Config X) ℂ) :
    Matrix (RegionConfig X D × ComplConfig X D) (RegionConfig X D × ComplConfig X D) ℂ :=
  reindex (cutEquiv X D) (cutEquiv X D) A

end Theory.Sites

end Support

end

section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Theory.Sites

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, DecidableEq (X v)]
  {D : Finset V}

/-- The placement `K ↦ K ⊗ 1` of a matrix on the configurations of the region `D`: the
operator on the whole system that acts as `K` on the sites of `D` and as the identity on the
other sites. -/
noncomputable def place (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  reindex (cutEquiv X D).symm (cutEquiv X D).symm
    (K ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ))

/-- Entries of a placed matrix: `(K ⊗ 1)_{στ}` is the entry of `K` at the parts of `σ` and
`τ` on `D` when `σ` and `τ` agree outside `D`, and zero otherwise. -/
theorem place_apply (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (σ τ : Config X) :
    place D K σ τ = if ∀ v ∉ D, σ v = τ v then K (fun v ↦ σ v) (fun v ↦ τ v) else 0 := by
  simp only [place, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply,
    Matrix.one_apply, cutEquiv_snd_eq_iff, mul_ite, mul_one, mul_zero]
  rfl

/-- In the coordinates of the cut along `D`, a placed matrix is `K ⊗ 1`. -/
theorem cutOperator_place (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    cutOperator D (place D K) =
      K ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) := by
  ext a b
  simp [place]

/-- A matrix on a region is recovered from its placement, at any configuration `y` of the
other sites. -/
theorem place_apply_cutEquiv_symm (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (a b : RegionConfig X D) (y : ComplConfig X D) :
    place D K ((cutEquiv X D).symm (a, y)) ((cutEquiv X D).symm (b, y)) = K a b := by
  simp [place]

section Algebra

variable (K K' : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)

@[simp]
theorem place_zero : place D (0 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) = 0 := by
  simp [place]

theorem place_add : place D (K + K') = place D K + place D K' := by
  simp [place, add_kronecker, submatrix_add]

theorem place_smul (c : ℂ) : place D (c • K) = c • place D K := by
  simp [place, smul_kronecker, submatrix_smul]

theorem place_conjTranspose : place D Kᴴ = (place D K)ᴴ := by
  simp [place, conjTranspose_kronecker, conjTranspose_submatrix]

@[simp]
theorem place_one [DecidableEq (RegionConfig X D)] :
    place D (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) = 1 := by
  obtain rfl : ‹DecidableEq (RegionConfig X D)› = Fintype.decidablePiFintype :=
    Subsingleton.elim _ _
  simp [place]

variable [∀ v, Fintype (X v)]

theorem place_mul [Fintype (RegionConfig X D)] : place D (K * K') = place D K * place D K' := by
  obtain rfl : ‹Fintype (RegionConfig X D)› = Pi.instFintype := Subsingleton.elim _ _
  simp only [place, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- The placement of the inverse is a right inverse of the placement. -/
theorem place_mul_place_inv [Fintype (RegionConfig X D)] [DecidableEq (RegionConfig X D)]
    {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ} (hK : IsUnit K.det) :
    place D K * place D K⁻¹ = 1 := by
  rw [← place_mul, mul_nonsing_inv _ hK, place_one]

/-- The placement of the inverse is a left inverse of the placement. -/
theorem place_inv_mul_place [Fintype (RegionConfig X D)] [DecidableEq (RegionConfig X D)]
    {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ} (hK : IsUnit K.det) :
    place D K⁻¹ * place D K = 1 := by
  rw [← place_mul, nonsing_inv_mul _ hK, place_one]

/-- The placement `K ↦ K ⊗ 1` as a unital `*`-homomorphism from the matrix algebra of a
region to the matrix algebra of the system. -/
noncomputable def placeHom (D : Finset V) :
    Matrix (RegionConfig X D) (RegionConfig X D) ℂ →⋆ₐ[ℂ] Matrix (Config X) (Config X) ℂ where
  toFun := place D
  map_one' := place_one
  map_mul' K K' := place_mul K K'
  map_zero' := place_zero
  map_add' K K' := place_add K K'
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, place_smul, place_one]
  map_star' K := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, place_conjTranspose]

@[simp]
theorem placeHom_apply : placeHom D K = place D K :=
  rfl

end Algebra

section Support

variable [∀ v, Fintype (X v)]

/-- A placed matrix is supported on its region. -/
theorem place_mem_supportedOperators (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    place D K ∈ supportedOperators X D := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [place_apply, ite_eq_right fun h ↦ hne (h v hv)]
  · rw [place_apply, place_apply, ite_eq_left h3, ite_eq_left h4,
      show (fun v : {v // v ∈ D} ↦ σ v) = fun v : {v // v ∈ D} ↦ σ' v from
        funext fun v ↦ h1 v.val v.property,
      show (fun v : {v // v ∈ D} ↦ τ v) = fun v : {v // v ∈ D} ↦ τ' v from
        funext fun v ↦ h2 v.val v.property]

/-- Every operator supported on a region is the placement of a matrix on that region. -/
theorem exists_eq_place_of_mem_supportedOperators {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) :
    ∃ K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ, A = place D K := by
  cases isEmpty_or_nonempty (Config X) with
  | inl _ => exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨σ₀⟩ := h
    refine ⟨Matrix.of fun a b ↦ A ((cutEquiv X D).symm (a, (cutEquiv X D σ₀).2))
      ((cutEquiv X D).symm (b, (cutEquiv X D σ₀).2)), ?_⟩
    ext σ τ
    rw [place_apply, of_apply]
    split_ifs with h
    · refine IsSupportedOn.apply_eq hA (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        fun v hv ↦ ?_
      · rw [cutEquiv_symm_apply_mem _ _ hv]
      · rw [cutEquiv_symm_apply_mem _ _ hv]
      · rw [cutEquiv_symm_apply_not_mem _ _ hv, cutEquiv_symm_apply_not_mem _ _ hv]
        exact iff_of_true (h v hv) rfl
    · push Not at h
      obtain ⟨v, hv, hne⟩ := h
      exact apply_eq_zero_of_mem_supportedOperators hA hv hne

end Support

section Order

variable [∀ v, Fintype (X v)]

/-- Placement does not increase the operator norm. -/
theorem norm_place_le (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    ‖place D K‖ ≤ ‖K‖ :=
  NonUnitalStarAlgHom.norm_apply_le (placeHom D) K

variable [∀ v, Nonempty (X v)]

omit [∀ v, Fintype (X v)] in
/-- When every basis type is nonempty, placement is injective. -/
theorem place_injective (D : Finset V) :
    Function.Injective (place (X := X) D) := by
  intro K K' h
  ext a b
  have y : ComplConfig X D := fun v ↦ Classical.arbitrary (X v)
  rw [← place_apply_cutEquiv_symm K a b y, ← place_apply_cutEquiv_symm K' a b y, h]

end Order

end Theory.Sites

end

section

open scoped BigOperators Matrix ComplexOrder

namespace Theory.Sites

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type*)

omit [Fintype V] in
/-- The sites outside a region split into a disjoint second region and the sites outside
their union. -/
def complementUnionEquiv (R T : Finset V) (h : Disjoint R T) :
    ComplConfig β R ≃ RegionConfig β T × ComplConfig β (R ∪ T) where
  toFun x := (fun v ↦ x ⟨v, fun hv ↦ Finset.disjoint_left.mp h hv v.property⟩,
    fun v ↦ x ⟨v, fun hv ↦ v.property (Finset.mem_union_left T hv)⟩)
  invFun x v := if hv : (v : V) ∈ T then x.1 ⟨v, hv⟩ else
    x.2 ⟨v, by simpa only [Finset.mem_union, not_or] using And.intro v.property hv⟩
  left_inv x := by funext v; dsimp; split <;> rfl
  right_inv x := by
    rcases x with ⟨x, y⟩
    apply Prod.ext
    · funext v
      simp only [dite_eq_left v.property]
    · funext v
      have hv : (v : V) ∉ T := fun hv ↦ v.property (Finset.mem_union_right R hv)
      simp only [dite_eq_right hv]

/-- Equal regions have canonically identified configuration spaces. -/
def configurationCongr {R T : Finset V} (h : R = T) :
    RegionConfig β R ≃ RegionConfig β T := h ▸ Equiv.refl _

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem configurationCongr_apply {R T : Finset V} (h : R = T)
    (x : RegionConfig β R) (v : T) :
    configurationCongr β h x v = x ⟨v, h.symm ▸ v.property⟩ := by
  subst T
  rfl

omit [Fintype V] in
/-- Reassociation of the restrictions of a configuration to disjoint regions. -/
theorem split_union_symm (R T : Finset V) (h : Disjoint R T)
    (a : RegionConfig β R) (b : RegionConfig β T)
    (c : ComplConfig β (R ∪ T)) :
    (cutEquiv β (R ∪ T)).symm ((regionUnionEquiv (β := β) h).symm (a, b), c) =
      (cutEquiv β R).symm (a, (complementUnionEquiv β R T h).symm (b, c)) := by
  funext v
  by_cases hvR : v ∈ R
  · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, hvR]
  · by_cases hvT : v ∈ T
    · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, complementUnionEquiv, hvR, hvT]
    · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, complementUnionEquiv, hvR, hvT]

variable [∀ v, Fintype (β v)]

variable {β} in
/-- The regional matrix of `ρ` on `R`: the partial trace over the configurations outside `R`. -/
noncomputable def regionMatrix (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) : Matrix (RegionConfig β R) (RegionConfig β R) ℂ :=
  Matrix.partialTraceRight
      (ρ.submatrix (cutEquiv β R).symm (cutEquiv β R).symm)

@[simp]
theorem regionMatrix_apply (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) (a b : RegionConfig β R) :
    regionMatrix ρ R a b = ∑ c : ComplConfig β R,
      ρ ((cutEquiv β R).symm (a, c)) ((cutEquiv β R).symm (b, c)) := rfl

/-- A regional partial trace of a positive matrix is positive. -/
theorem regionMatrix_posSemidef
    {ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ} (hρ : ρ.PosSemidef)
    (R : Finset V) : (regionMatrix ρ R).PosSemidef :=
  (hρ.submatrix (cutEquiv β R).symm).partialTraceRight

/-- Regional reduction preserves the full complex trace. -/
@[simp]
theorem trace_regionMatrix (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) : (regionMatrix ρ R).trace = ρ.trace := by
  rw [regionMatrix, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv]

/-- Reducing a disjoint union and then tracing its second region gives the
same matrix as reducing directly to the first region. -/
theorem partialTraceRight_regionMatrix_union
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R T : Finset V) (h : Disjoint R T) :
    Matrix.partialTraceRight ((regionMatrix ρ (R ∪ T)).submatrix
        (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm) =
      regionMatrix ρ R := by
  ext a a'
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, regionMatrix_apply]
  simp_rw [split_union_symm]
  simpa only [Fintype.sum_prod_type] using
    (complementUnionEquiv β R T h).symm.sum_comp
      (fun c ↦ ρ ((cutEquiv β R).symm (a, c)) ((cutEquiv β R).symm (a', c)))

omit [Fintype V] [∀ v, Fintype (β v)] in
/-- Swapping two disjoint regions swaps the factors of their union coordinates. -/
theorem regionUnionEquiv_symm_swap (R T : Finset V) (h : Disjoint R T)
    (a : RegionConfig β R) (b : RegionConfig β T) :
    configurationCongr β (Finset.union_comm R T)
        ((regionUnionEquiv (β := β) h).symm (a, b)) =
      (regionUnionEquiv (β := β) h.symm).symm (b, a) := by
  funext v
  by_cases hvR : (v : V) ∈ R
  · have hvT : (v : V) ∉ T := fun hvT ↦ Finset.disjoint_left.mp h hvR hvT
    simp [configurationCongr_apply, regionUnionEquiv, hvR, hvT]
  · have hvT : (v : V) ∈ T := (Finset.mem_union.mp v.property).resolve_right hvR
    simp [configurationCongr_apply, regionUnionEquiv, hvR, hvT]

/-- Rewriting the region only reindexes its reduced matrix. -/
theorem regionMatrix_congr_region
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    {R T : Finset V} (h : R = T) :
    (regionMatrix ρ T).submatrix (configurationCongr β h)
        (configurationCongr β h) =
      regionMatrix ρ R := by
  subst T
  rfl

/-- The left marginal of a reduced disjoint union is its second regional reduction. -/
theorem partialTraceLeft_regionMatrix_union
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R T : Finset V) (h : Disjoint R T) :
    Matrix.partialTraceLeft ((regionMatrix ρ (R ∪ T)).submatrix
        (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm) =
      regionMatrix ρ T := by
  have hswap :
      (regionMatrix ρ (R ∪ T)).submatrix
          (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm =
        ((regionMatrix ρ (T ∪ R)).submatrix
          (regionUnionEquiv (β := β) h.symm).symm (regionUnionEquiv (β := β) h.symm).symm).submatrix
            Prod.swap Prod.swap := by
    rw [← regionMatrix_congr_region β ρ (Finset.union_comm R T)]
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [Matrix.submatrix_apply, regionUnionEquiv_symm_swap, Prod.swap_prod_mk]
  rw [hswap]
  exact partialTraceRight_regionMatrix_union β ρ T R h.symm

end Theory.Sites

end

section

open Complex Matrix
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Theory.Sites

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

section OneSided

variable {B : Finset V}

/-- A term supported inside `B` is, in cut coordinates, a matrix on `B` tensored with the
identity: its slice at any configuration `y₀` of `Bᶜ`. -/
theorem IsSupportedOn.cutOperator_eq_kronecker_one {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : Theory.Sites.IsSupportedOn X D) (hDB : D ⊆ B)
    (y₀ : (v : {v // v ∉ B}) → Fin (n v)) :
    Theory.Sites.cutOperator B X
        = (fun x x' ↦ Theory.Sites.cutOperator B X (x, y₀) (x', y₀)) ⊗ₖ (1 : Matrix _ _ ℂ) := by
  classical
  ext ⟨x, y⟩ ⟨x', y'⟩
  change Theory.Sites.cutOperator B X (x, y) (x', y') =
    Theory.Sites.cutOperator B X (x, y₀) (x', y₀) * (1 : Matrix _ _ ℂ) y y'
  simp only [reindex_apply, submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hy
  · subst hy
    refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [Theory.Sites.cutEquiv_symm_apply_mem _ _ (hDB hv), Theory.Sites.cutEquiv_symm_apply_mem _ _
        (hDB hv)]
    · rw [Theory.Sites.cutEquiv_symm_apply_mem _ _ (hDB hv), Theory.Sites.cutEquiv_symm_apply_mem _ _
        (hDB hv)]
    · by_cases hvB : v ∈ B
      · simp only [Theory.Sites.cutEquiv_symm_apply_mem _ _ hvB]
      · simp only [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ hvB]
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    refine hX.1 _ _ ⟨w.val, fun h ↦ w.property (hDB h), ?_⟩
    rwa [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ w.property,
      Theory.Sites.cutEquiv_symm_apply_not_mem _ _ w.property]

/-- A term supported inside `B` acts on the first cut factor only. -/
theorem IsSupportedOn.isOneSided_of_subset {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : Theory.Sites.IsSupportedOn X D) (hDB : D ⊆ B)
    (y₀ : (v : {v // v ∉ B}) → Fin (n v)) : Matrix.IsOneSided (Theory.Sites.cutOperator B X) :=
  Or.inl ⟨_, hX.cutOperator_eq_kronecker_one hDB y₀⟩

omit [Fintype V] in
/-- A term supported outside `B` is, in cut coordinates, the identity tensored with a matrix
on `Bᶜ`: its slice at any configuration `x₀` of `B`. -/
theorem IsSupportedOn.cutOperator_eq_one_kronecker {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : Theory.Sites.IsSupportedOn X D) (hDB : Disjoint D B)
    (x₀ : (v : {v // v ∈ B}) → Fin (n v)) :
    Theory.Sites.cutOperator B X
        = (1 : Matrix _ _ ℂ) ⊗ₖ (fun y y' ↦ Theory.Sites.cutOperator B X (x₀, y) (x₀, y')) := by
  classical
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hnot : ∀ v ∈ D, v ∉ B := fun v hv hvB ↦ Finset.disjoint_left.mp hDB hv hvB
  change Theory.Sites.cutOperator B X (x, y) (x', y') =
    (1 : Matrix _ _ ℂ) x x' * Theory.Sites.cutOperator B X (x₀, y) (x₀, y')
  simp only [reindex_apply, submatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hx
  · subst hx
    refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ (hnot v hv), Theory.Sites.cutEquiv_symm_apply_not_mem
        _ _ (hnot v hv)]
    · rw [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ (hnot v hv), Theory.Sites.cutEquiv_symm_apply_not_mem
        _ _ (hnot v hv)]
    · by_cases hvB : v ∈ B
      · simp only [Theory.Sites.cutEquiv_symm_apply_mem _ _ hvB]
      · simp only [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ hvB]
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
    refine hX.1 _ _ ⟨w.val, fun h ↦ hnot _ h w.property, ?_⟩
    rwa [Theory.Sites.cutEquiv_symm_apply_mem _ _ w.property,
      Theory.Sites.cutEquiv_symm_apply_mem _ _ w.property]

/-- A term supported outside `B` acts on the second cut factor only. -/
theorem IsSupportedOn.isOneSided_of_disjoint {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    {D : Finset V} (hX : Theory.Sites.IsSupportedOn X D) (hDB : Disjoint D B)
    (x₀ : (v : {v // v ∈ B}) → Fin (n v)) : Matrix.IsOneSided (Theory.Sites.cutOperator B X) :=
  Or.inr ⟨_, hX.cutOperator_eq_one_kronecker hDB x₀⟩

end OneSided

section Decomposition

variable {B D : Finset V}

/-- Configurations of `D ∩ B`. -/
abbrev InnerConfig (n : V → ℕ) (B D : Finset V) := (w : {v // v ∈ D ∧ v ∈ B}) → Fin (n w)

/-- Configurations of `B \ D`. -/
abbrev OuterConfig (n : V → ℕ) (B D : Finset V) := (w : {v // v ∉ D ∧ v ∈ B}) → Fin (n w)

/-- Glue configurations of `D ∩ B` and `B \ D` into a configuration of `B`. -/
def glueConfig (a : Theory.Sites.InnerConfig n B D) (q : Theory.Sites.OuterConfig n B D) :
    (v : {v // v ∈ B}) → Fin (n v) :=
  fun v ↦ if h : v.val ∈ D then a ⟨v.val, h, v.property⟩ else q ⟨v.val, h, v.property⟩

/-- Restriction of a configuration of `B` to `D ∩ B`. -/
def innerPart (x : (v : {v // v ∈ B}) → Fin (n v)) : Theory.Sites.InnerConfig n B D :=
  fun w ↦ x ⟨w.val, w.property.2⟩

/-- Restriction of a configuration of `B` to `B \ D`. -/
def outerPart (x : (v : {v // v ∈ B}) → Fin (n v)) : Theory.Sites.OuterConfig n B D :=
  fun w ↦ x ⟨w.val, w.property.2⟩

omit [Fintype V] in
theorem eq_glueConfig_iff (x : (v : {v // v ∈ B}) → Fin (n v)) (a : Theory.Sites.InnerConfig n B D)
    (q : Theory.Sites.OuterConfig n B D) :
    x = Theory.Sites.glueConfig a q ↔ a = Theory.Sites.innerPart x ∧ q = Theory.Sites.outerPart x := by
  constructor
  · rintro rfl
    refine ⟨funext fun w ↦ ?_, funext fun w ↦ ?_⟩
    · simp [Theory.Sites.innerPart, Theory.Sites.glueConfig, w.property.1]
    · simp [Theory.Sites.outerPart, Theory.Sites.glueConfig, w.property.1]
  · rintro ⟨rfl, rfl⟩
    funext v
    by_cases h : v.val ∈ D <;> simp [Theory.Sites.glueConfig, Theory.Sites.innerPart, Theory.Sites.outerPart, h]

omit [Fintype V] in
@[simp] theorem outerPart_glueConfig (a : Theory.Sites.InnerConfig n B D)
    (q : Theory.Sites.OuterConfig n B D) : Theory.Sites.outerPart (Theory.Sites.glueConfig a q) = q :=
  (((Theory.Sites.eq_glueConfig_iff _ a q).mp rfl).2).symm

/-- The isometry `ℂ^{B \ D} → ℂ^B`, `e_q ↦ e_{(a, q)}`. -/
noncomputable def glueIsometry (a : Theory.Sites.InnerConfig n B D) :
    Matrix ((v : {v // v ∈ B}) → Fin (n v)) (Theory.Sites.OuterConfig n B D) ℂ :=
  fun x q ↦ if x = Theory.Sites.glueConfig a q then 1 else 0

/-- The isometry `ℂ^{Bᶜ} → ℂ^B ⊗ ℂ^{Bᶜ}`, `e_y ↦ e_{x} ⊗ e_y`. -/
noncomputable def sliceIsometry (x₀ : (v : {v // v ∈ B}) → Fin (n v)) :
    Matrix (((v : {v // v ∈ B}) → Fin (n v)) × ((v : {v // v ∉ B}) → Fin (n v)))
      ((v : {v // v ∉ B}) → Fin (n v)) ℂ :=
  fun z y ↦ if z = (x₀, y) then 1 else 0

/-- The gluing isometry is the inclusion of basis vectors along `q ↦ glueConfig a q`. -/
theorem glueIsometry_conjTranspose_mul_self (a : Theory.Sites.InnerConfig n B D) :
    (Theory.Sites.glueIsometry a)ᴴ * Theory.Sites.glueIsometry a = 1 := by
  have he : Theory.Sites.glueIsometry a = basisInclusion ⟨Theory.Sites.glueConfig a, fun q q' h ↦ by
      rw [← Theory.Sites.outerPart_glueConfig a q, h, Theory.Sites.outerPart_glueConfig]⟩ := by
    ext x q
    simp [Theory.Sites.glueIsometry, basisInclusion, Matrix.one_apply]; rfl
  rw [he]
  exact basisInclusion_isIsometry _

/-- The slice isometry is the inclusion of basis vectors along `y ↦ (x₀, y)`. -/
theorem sliceIsometry_conjTranspose_mul_self (x₀ : (v : {v // v ∈ B}) → Fin (n v)) :
    (Theory.Sites.sliceIsometry x₀)ᴴ * Theory.Sites.sliceIsometry x₀ = 1 := by
  have he : Theory.Sites.sliceIsometry x₀ =
      basisInclusion ⟨fun y ↦ (x₀, y), Prod.mk_right_injective x₀⟩ := by
    ext z y
    simp [Theory.Sites.sliceIsometry, basisInclusion, Matrix.one_apply]
  rw [he]
  exact basisInclusion_isIsometry _

theorem glueIsometry_mul_conjTranspose_apply (a b : Theory.Sites.InnerConfig n B D)
    (x x' : (v : {v // v ∈ B}) → Fin (n v)) :
    (Theory.Sites.glueIsometry a * (Theory.Sites.glueIsometry b)ᴴ) x x' =
      if a = Theory.Sites.innerPart x ∧ b = Theory.Sites.innerPart x' ∧ Theory.Sites.outerPart (D :=
          D) x = Theory.Sites.outerPart x' then 1
      else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Theory.Sites.glueIsometry, apply_ite (star : ℂ → ℂ),
      star_one,
    star_zero]
  rw [Finset.sum_eq_single (Theory.Sites.outerPart x)]
  · simp only [Theory.Sites.eq_glueConfig_iff, and_true]
    split_ifs <;> simp_all
  · intro q _ hq
    simp [Theory.Sites.eq_glueConfig_iff, hq]
  · simp

theorem sliceIsometry_conj_apply (X : Matrix (((v : {v // v ∈ B}) → Fin (n v)) ×
      ((v : {v // v ∉ B}) → Fin (n v))) (((v : {v // v ∈ B}) → Fin (n v)) ×
      ((v : {v // v ∉ B}) → Fin (n v))) ℂ) (x₀ x₁ : (v : {v // v ∈ B}) → Fin (n v))
    (y y' : (v : {v // v ∉ B}) → Fin (n v)) :
    ((Theory.Sites.sliceIsometry x₀)ᴴ * X * Theory.Sites.sliceIsometry x₁) y y' = X (x₀, y) (x₁, y') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Theory.Sites.sliceIsometry,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The dimension of the configurations on the inside portion of a designated support.
Polynomial-PEPS manuscript, `03-patches.tex`, lines 302–309. -/
theorem card_innerConfig :
    Fintype.card (Theory.Sites.InnerConfig n B D) = ∏ v ∈ D ∩ B, n v := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (D ∩ B) (by simp) n).symm

theorem card_innerConfig_le (hn : ∀ v ∈ D, 1 ≤ n v) :
    Fintype.card (Theory.Sites.InnerConfig n B D) ≤ ∏ v ∈ D, n v := by
  rw [Theory.Sites.card_innerConfig]
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_left
    fun v hv _ ↦ hn v hv

/-- **Matrix-unit decomposition across a cut.** An operator supported on `D` is, in cut
coordinates, a sum of at most `card (Theory.Sites.InnerConfig n B D)²` products `c ⊗ d'` with `‖c‖ ≤ 1`
    and
`‖d'‖ ≤ ‖X‖`. The factors are the matrix units on `D ∩ B`, tensored with the identity on
`B \ D`, and the corresponding compressions of `X`.
Area-law manuscript, proof of Lemma 3.1, `02-initial.tex`, lines 126–133;
Polynomial-PEPS manuscript, `03-patches.tex`, lines 302–319. -/
theorem IsSupportedOn.hasProductDecomposition_inner {X : Matrix
    (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}
    (hX : Theory.Sites.IsSupportedOn X D) (σ₀ : (∀ v, Fin (n v))) {c₀ : ℝ}
    (hXn : ‖X‖ ≤ c₀) :
    Matrix.HasProductDecomposition (Theory.Sites.cutOperator B X) c₀ (Fintype.card
        (Theory.Sites.InnerConfig n B D) ^ 2) := by
  classical
  set q₀ : Theory.Sites.OuterConfig n B D := Theory.Sites.outerPart ((Theory.Sites.cutEquiv (fun v ↦ Fin (n v))
      B) σ₀).1
  set e := Fintype.equivFin (Theory.Sites.InnerConfig n B D × Theory.Sites.InnerConfig n B D)
  set c : Theory.Sites.InnerConfig n B D × Theory.Sites.InnerConfig n B D → Matrix ((v : {v // v ∈ B}) → Fin
      (n v))
      ((v : {v // v ∈ B}) → Fin (n v)) ℂ :=
    fun p ↦ Theory.Sites.glueIsometry p.1 * (Theory.Sites.glueIsometry p.2)ᴴ
  set d : Theory.Sites.InnerConfig n B D × Theory.Sites.InnerConfig n B D → Matrix ((v : {v // v ∉ B}) → Fin
      (n v))
      ((v : {v // v ∉ B}) → Fin (n v)) ℂ :=
    fun p ↦ (Theory.Sites.sliceIsometry (Theory.Sites.glueConfig p.1 q₀))ᴴ * Theory.Sites.cutOperator B X *
      Theory.Sites.sliceIsometry (Theory.Sites.glueConfig p.2 q₀)
  refine ⟨Fintype.card (Theory.Sites.InnerConfig n B D × Theory.Sites.InnerConfig n B D), fun k ↦ c
      (e.symm k),
    fun k ↦ d (e.symm k), ?_, ?_, fun k ↦ ?_⟩
  · simp [Fintype.card_prod, sq]
  · rw [Equiv.sum_comp e.symm (fun p ↦ c p ⊗ₖ d p)]
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [Matrix.sum_apply]
    change _ = ∑ p, c p x x' * d p y y'
    simp only [c, d, Theory.Sites.glueIsometry_mul_conjTranspose_apply,
        Theory.Sites.sliceIsometry_conj_apply, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_eq_single (Theory.Sites.innerPart x, Theory.Sites.innerPart x')]
    · simp only [true_and]
      split_ifs with hq
      · refine hX.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        · by_cases hvB : v ∈ B
          · simp only [Theory.Sites.cutEquiv_symm_apply_mem _ _ hvB]
            simp [Theory.Sites.glueConfig, hv, Theory.Sites.innerPart]
          · simp only [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ hvB]
        · by_cases hvB : v ∈ B
          · simp only [Theory.Sites.cutEquiv_symm_apply_mem _ _ hvB]
            simp [Theory.Sites.glueConfig, hv, Theory.Sites.innerPart]
          · simp only [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ hvB]
        · by_cases hvB : v ∈ B
          · simp only [Theory.Sites.cutEquiv_symm_apply_mem _ _ hvB]
            have hxv : x ⟨v, hvB⟩ = x' ⟨v, hvB⟩ := congrFun hq ⟨v, hv, hvB⟩
            simp [Theory.Sites.glueConfig, hv, hxv]
          · simp only [Theory.Sites.cutEquiv_symm_apply_not_mem _ _ hvB]
      · obtain ⟨w, hw⟩ := Function.ne_iff.mp hq
        refine hX.1 _ _ ⟨w.val, w.property.1, ?_⟩
        rwa [Theory.Sites.cutEquiv_symm_apply_mem _ _ w.property.2,
          Theory.Sites.cutEquiv_symm_apply_mem _ _ w.property.2]
    · rintro ⟨a, b⟩ _ hab
      refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
      rintro ⟨rfl, rfl, -⟩
      exact hab rfl
    · simp
  · have hc : ‖c (e.symm k)‖ ≤ 1 := by
      refine (l2_opNorm_mul _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      have h1 := Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
        (Theory.Sites.glueIsometry_conjTranspose_mul_self (e.symm k).1)
      have h2 := Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
        (Theory.Sites.glueIsometry_conjTranspose_mul_self (e.symm k).2)
      nlinarith [norm_nonneg (Theory.Sites.glueIsometry (B := B) (e.symm k).1),
        norm_nonneg (Theory.Sites.glueIsometry (B := B) (e.symm k).2)]
    have hd : ‖d (e.symm k)‖ ≤ ‖X‖ := by
      have h1 := Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
        (Theory.Sites.sliceIsometry_conjTranspose_mul_self (n := n)
            (Theory.Sites.glueConfig (e.symm k).1 q₀))
      have h2 := Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
        (Theory.Sites.sliceIsometry_conjTranspose_mul_self (n := n)
            (Theory.Sites.glueConfig (e.symm k).2 q₀))
      have h3 : ‖Theory.Sites.cutOperator B X‖ = ‖X‖ := Matrix.l2_opNorm_reindex_equiv _ X
      calc ‖d (e.symm k)‖ ≤ ‖(Theory.Sites.sliceIsometry (Theory.Sites.glueConfig (e.symm k).1 q₀))ᴴ‖ *
            ‖Theory.Sites.cutOperator B X‖
                * ‖Theory.Sites.sliceIsometry (Theory.Sites.glueConfig (e.symm k).2 q₀)‖ := by
            refine (l2_opNorm_mul _ _).trans ?_
            gcongr
            exact l2_opNorm_mul _ _
        _ ≤ 1 * ‖X‖ * 1 := by
            rw [l2_opNorm_conjTranspose, h3]
            gcongr
        _ = ‖X‖ := by ring
    calc ‖c (e.symm k)‖ * ‖d (e.symm k)‖ ≤ 1 * ‖X‖ :=
          mul_le_mul hc hd (norm_nonneg _) zero_le_one
      _ ≤ c₀ := by rw [one_mul]; exact hXn

/-- The full designated-support bound follows from the inside-support matrix-unit count.
Area-law manuscript, proof of Lemma 3.1, `02-initial.tex`, lines 126–133. -/
theorem IsSupportedOn.hasProductDecomposition {X : Matrix (∀ v, Fin (n v))
    (∀ v, Fin (n v)) ℂ}
    (hX : Theory.Sites.IsSupportedOn X D) (σ₀ : (∀ v, Fin (n v))) (hn : ∀ v ∈ D, 1 ≤
        n v) {c₀ : ℝ}
    (hXn : ‖X‖ ≤ c₀) :
    Matrix.HasProductDecomposition (Theory.Sites.cutOperator B X) c₀ ((∏ v ∈ D, n v) ^ 2) := by
  obtain ⟨M, c, d, hM, hdec, hcd⟩ := hX.hasProductDecomposition_inner (B := B) σ₀ hXn
  refine ⟨M, c, d, hM.trans ?_, hdec, hcd⟩
  exact Nat.pow_le_pow_left (Theory.Sites.card_innerConfig_le hn) 2

end Decomposition

end Theory.Sites

end

section

open Matrix
open scoped Kronecker

namespace Theory.Sites

variable {V : Type*} [DecidableEq V] {β : V → Type*}

variable [Fintype V] [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

/-- **Lifts of product operators on a disjoint union.** For disjoint regions `X` and `T`,
`lift_{X ∪ T} (A ⊗ B) = lift_X A · lift_T B`. -/
theorem place_union_kronecker {X T : Finset V} (hXT : Disjoint X T)
    (A : Matrix (RegionConfig β X) (RegionConfig β X) ℂ)
    (B : Matrix (RegionConfig β T) (RegionConfig β T) ℂ) :
    place (X ∪ T) (reindex (regionUnionEquiv hXT).symm (regionUnionEquiv hXT).symm
      (A ⊗ₖ B)) = place X A * place T B := by
  have hTX : ∀ v ∈ T, v ∉ X := fun v hv hvX ↦ Finset.disjoint_left.mp hXT hvX hv
  have hXT' : ∀ v ∈ X, v ∉ T := fun v hv hvT ↦ Finset.disjoint_left.mp hXT hv hvT
  ext σ τ
  rw [Matrix.mul_apply, place_apply]
  by_cases h : ∀ v ∉ X ∪ T, σ v = τ v
  · rw [ite_eq_left h]
    set ρ : Config β := fun v ↦ if v ∈ X then τ v else σ v
    rw [Finset.sum_eq_single ρ]
    · rw [place_apply, place_apply, ite_eq_left, ite_eq_left]
      · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply]
        congr 1
        · congr 1
          funext v
          simp [ρ, v.property]
        · congr 1
          funext v
          simp [ρ, hTX v.val v.property]
      · intro v hv
        by_cases hvX : v ∈ X
        · simp [ρ, hvX]
        · simp only [ρ, hvX, ite_false]
          exact h v (by simp [hv, hvX])
      · intro v hv
        simp [ρ, hv]
    · intro ρ' _ hne
      obtain ⟨v, hv⟩ : ∃ v, ρ' v ≠ ρ v := by
        by_contra hcon
        push Not at hcon
        exact hne (funext hcon)
      by_cases hvX : v ∈ X
      · have : ρ' v ≠ τ v := by simpa [ρ, hvX] using hv
        rw [place_apply T, ite_eq_right (fun hc ↦ this (hc v (hXT' v hvX))), mul_zero]
      · have : σ v ≠ ρ' v := fun he ↦ hv (by simp [ρ, hvX, he])
        rw [place_apply X, ite_eq_right (fun hc ↦ this (hc v hvX)), zero_mul]
    · intro hρ; exact absurd (Finset.mem_univ ρ) hρ
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun ρ _ ↦ ?_).symm
    rw [place_apply, place_apply]
    by_cases h1 : ∀ v ∉ X, σ v = ρ v
    · by_cases h2 : ∀ v ∉ T, ρ v = τ v
      · exact absurd (fun v hv ↦ by
          simp only [Finset.mem_union, not_or] at hv
          exact (h1 v hv.1).trans (h2 v hv.2)) h
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end Theory.Sites

end

section

open Complex Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

namespace Theory.Sites

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)]

/-- A vector expressed in the coordinates of a regional cut. -/
noncomputable abbrev cutVector (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (RegionConfig X D × ComplConfig X D) :=
  WithLp.toLp 2 fun x ↦ φ ((cutEquiv X D).symm x)

/-- Cutting a vector preserves its Euclidean norm. -/
@[simp] theorem norm_cutVector (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    ‖cutVector D φ‖ = ‖φ‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X D)).norm_map φ

/-- The regional state `ρ_{φ,D} = Tr_{Dᶜ} |φ⟩⟨φ|`: the regional matrix of the projection onto
`φ`. -/
noncomputable def regionState (φ : EuclideanSpace ℂ (Config X)) (D : Finset V) :
    Matrix (RegionConfig X D) (RegionConfig X D) ℂ :=
  regionMatrix (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) D

/-- The regional state in the coordinates of the cut along `D`: the partial trace of the outer
product of the cut vector. -/
theorem regionState_eq_partialTraceRight_cutVector (D : Finset V)
    (φ : EuclideanSpace ℂ (Config X)) :
    regionState φ D = partialTraceRight
      (vecMulVec (WithLp.ofLp (cutVector D φ)) (star (WithLp.ofLp (cutVector D φ)))) := by
  rfl

/-- Regional pure-state matrices are positive semidefinite. -/
theorem regionState_posSemidef (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).PosSemidef :=
  regionMatrix_posSemidef X (posSemidef_vecMulVec_self_star _) D

/-- Regional pure-state matrices are Hermitian. -/
theorem regionState_isHermitian (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).IsHermitian :=
  (regionState_posSemidef D φ).isHermitian

/-- The trace of a regional state is the squared norm of the original vector. -/
theorem trace_regionState (D : Finset V) (φ : EuclideanSpace ℂ (Config X)) :
    (regionState φ D).trace = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [regionState, trace_regionMatrix, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp

/-- A unit vector has regional states of unit trace. -/
theorem trace_regionState_eq_one {D : Finset V} {φ : EuclideanSpace ℂ (Config X)}
    (hφ : ‖φ‖ = 1) : (regionState φ D).trace = 1 := by
  rw [trace_regionState, hφ]
  simp

variable [∀ v, DecidableEq (X v)]

/-- The entropy `S_Ω(D)` of the regional state of `Ω` on `D`. -/
noncomputable def regionEntropy (Ω : EuclideanSpace ℂ (Config X)) (D : Finset V) : ℝ :=
  vonNeumannEntropy (regionState Ω D) (regionState_isHermitian D Ω)

variable {D : Finset V}

/-- **Expectations of lifted operators.** `⟨φ, lift_D K φ⟩ = Tr (ρ_{φ,D} K)`. -/
theorem inner_place (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (φ : EuclideanSpace ℂ (Config X)) :
    ⟪φ, toEuclideanLin (place D K) φ⟫_ℂ = (regionState φ D * K).trace := by
  rw [inner_toEuclideanLin_eq_trace, regionState_eq_partialTraceRight_cutVector,
    trace_partialTraceRight_mul]
  have hv : vecMulVec (WithLp.ofLp (cutVector D φ)) (star (WithLp.ofLp (cutVector D φ))) =
      (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))).submatrix (cutEquiv X D).symm
        (cutEquiv X D).symm := by
    ext a b; simp [vecMulVec_apply]
  rw [hv, place, reindex_apply, Equiv.symm_symm,
    ← trace_submatrix_equiv (cutEquiv X D).symm,
    ← submatrix_mul_equiv _ _ _ (cutEquiv X D).symm]
  simp

/-- Expectations of reindexed regional states. -/
theorem trace_regionState_submatrix_mul {D : Finset V} {κ : Type*} [Fintype κ]
    (f : RegionConfig X D ≃ κ) (Ω : EuclideanSpace ℂ (Config X)) (K : Matrix κ κ ℂ) :
    ((regionState Ω D).submatrix f.symm f.symm * K).trace =
      ⟪Ω, toEuclideanLin (place D (K.submatrix f f)) Ω⟫_ℂ := by
  rw [inner_place]
  have : (regionState Ω D).submatrix f.symm f.symm * K =
      (regionState Ω D * K.submatrix f f).submatrix f.symm f.symm := by
    rw [← submatrix_mul_equiv _ _ _ f.symm, submatrix_submatrix]
    simp
  rw [this, trace_submatrix_equiv]

omit [∀ v, DecidableEq (X v)] in
/-- The `B` marginal of the `B ∪ C` state. -/
theorem partialTraceRight_regionState_union {B C : Finset V} (hBC : Disjoint B C)
    (Ω : EuclideanSpace ℂ (Config X)) :
    partialTraceRight ((regionState Ω (B ∪ C)).submatrix (regionUnionEquiv hBC).symm
      (regionUnionEquiv hBC).symm) = regionState Ω B := by
  classical
  refine eq_of_forall_trace_mul_eq fun N ↦ ?_
  rw [trace_partialTraceRight_mul, trace_regionState_submatrix_mul, ← inner_place]
  have h : (N ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ)).submatrix
      (regionUnionEquiv hBC) (regionUnionEquiv hBC) =
      reindex (regionUnionEquiv hBC).symm (regionUnionEquiv hBC).symm
        (N ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ)) := by
    rw [reindex_apply, Equiv.symm_symm]
  rw [h, place_union_kronecker, place_one, Matrix.mul_one]

/-- **The trace argument.** If `K` is invertible and commutes with the regional state
`ρ_{φ,D}`, then conjugating a lifted observable by the lift of `K` does not change its
expectation in `φ`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 368–372. -/
theorem inner_place_conj_eq [Fintype (RegionConfig X D)]
    [DecidableEq (RegionConfig X D)] {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (hK : IsUnit K.det) {φ : EuclideanSpace ℂ (Config X)}
    (hcomm : K * regionState φ D = regionState φ D * K)
    (A : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    ⟪φ, toEuclideanLin (place D K * place D A * place D K⁻¹) φ⟫_ℂ =
      ⟪φ, toEuclideanLin (place D A) φ⟫_ℂ := by
  obtain rfl : ‹Fintype (RegionConfig X D)› = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (RegionConfig X D)› = Fintype.decidablePiFintype :=
    Subsingleton.elim _ _
  rw [← place_mul, ← place_mul, inner_place, inner_place]
  have h1 : K⁻¹ * regionState φ D * K = regionState φ D := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.one_mul]
  calc (regionState φ D * (K * A * K⁻¹)).trace
      = (K⁻¹ * regionState φ D * K * A).trace := by
        rw [show K⁻¹ * regionState φ D * K * A = K⁻¹ * (regionState φ D * K * A) by
          simp only [Matrix.mul_assoc], trace_mul_comm K⁻¹]
        simp only [Matrix.mul_assoc]
    _ = (regionState φ D * A).trace := by rw [h1]

/-- The trace argument for an arbitrary operator supported on `D`. -/
theorem inner_conj_eq_of_mem_supportedOperators [Fintype (RegionConfig X D)]
    [DecidableEq (RegionConfig X D)] {K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    (hK : IsUnit K.det) {φ : EuclideanSpace ℂ (Config X)}
    (hcomm : K * regionState φ D = regionState φ D * K)
    {Y : Matrix (Config X) (Config X) ℂ} (hY : Y ∈ supportedOperators X D) :
    ⟪φ, toEuclideanLin (place D K * Y * place D K⁻¹) φ⟫_ℂ =
      ⟪φ, toEuclideanLin Y φ⟫_ℂ := by
  obtain rfl : ‹Fintype (RegionConfig X D)› = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (RegionConfig X D)› = Fintype.decidablePiFintype :=
    Subsingleton.elim _ _
  obtain ⟨A, rfl⟩ := exists_eq_place_of_mem_supportedOperators hY
  exact inner_place_conj_eq hK hcomm A

end Theory.Sites

namespace Theory.Buffer

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- Expectations can be computed in cut coordinates. -/
theorem inner_cutOperator (B : Finset V) (Y : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (φ : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ⟪Theory.Sites.cutVector B φ, toEuclideanLin (Theory.Sites.cutOperator B Y) (Theory.Sites.cutVector B φ)⟫_ℂ =
      ⟪φ, toEuclideanLin Y φ⟫_ℂ := by
  rw [Matrix.inner_toEuclideanLin_eq_trace, Matrix.inner_toEuclideanLin_eq_trace]
  have hv : vecMulVec (WithLp.ofLp (Theory.Sites.cutVector B φ))
      (star (WithLp.ofLp (Theory.Sites.cutVector B φ))) =
      (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))).submatrix
          (Theory.Sites.cutEquiv (fun v ↦ Fin (n v)) B).symm
        (Theory.Sites.cutEquiv (fun v ↦ Fin (n v)) B).symm := by
    ext a b; simp [vecMulVec_apply]
  rw [hv, Theory.Sites.cutOperator, reindex_apply, submatrix_mul_equiv, trace_submatrix_equiv]

end Theory.Buffer

end
