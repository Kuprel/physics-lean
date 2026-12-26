import math.StateAutomorphisms

/-!
# Wigner's theorem for affine symmetries in finite dimension

The affine hypothesis is the one in Kadison (1965). Unlike the general ray
theorem of Wigner and Bargmann, the argument here has a real-linear action
on Hermitian matrices available. We align the computational basis and the
ray of the all-ones vector. Preservation of squares then fixes the absolute
value of every matrix entry. The all-ones ray fixes its real part. Changing
one coordinate of that vector to i tests a whole row at once. Rank one
forces the same choice of complex conjugation throughout the row, and
Hermitian symmetry forces the rows to agree.
-/

namespace Theory.KadisonWigner
open Matrix Universal StateAutomorphisms
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
variable {Φ : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ}

/-- Change of basis on matrices. -/
def conjN (U : M) : M →ₗ[ℝ] M where
  toFun A := U * A * Uᴴ
  map_add' A B := by rw [mul_add, add_mul]
  map_smul' r A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem conjN_apply (U A : M) : conjN U A = U * A * Uᴴ := rfl

theorem conjN_mul (U V A : M) : conjN (U * V) A = conjN U (conjN V A) := by
  simp only [conjN_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem conjN_ketbra (U : M) (v : ι → ℂ) :
    conjN U (ketbra v v) = ketbra (U *ᵥ v) (U *ᵥ v) := by
  simp only [conjN_apply, ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem transpose_densities :
    (fun A : M => Aᵀ) '' densities ι = densities ι := by
  apply Set.Subset.antisymm
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨hA.1.transpose, by rw [trace_transpose, hA.2]⟩
  · intro A hA
    exact ⟨Aᵀ, ⟨hA.1.transpose, by rw [trace_transpose, hA.2]⟩, transpose_transpose _⟩

variable [DecidableEq ι]

@[simp] theorem conjN_one (A : M) : conjN 1 A = A := by simp [conjN_apply]

theorem conjN_inv {U : M} (hU : Uᴴ * U = 1) (A : M) :
    conjN Uᴴ (conjN U A) = A := by rw [← conjN_mul, hU, conjN_one]

theorem conjN_onto {U : M} (hU : Uᴴ * U = 1) :
    ⇑(conjN U) '' densities ι = densities ι := by
  have hm {V A : M} (hV : Vᴴ * V = 1) (h : A ∈ densities ι) : conjN V A ∈ densities ι := by
    obtain ⟨hp, ht, _⟩ := Capacity.unitary_keeps_states V A hV h.1 h.2
    exact ⟨hp, ht⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨A, hA, rfl⟩
    exact hm hU hA
  · intro A hA
    have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    exact ⟨conjN Uᴴ A, hm (by rwa [conjTranspose_conjTranspose]) hA,
      by rw [← conjN_mul, hv, conjN_one]⟩

theorem change_basis {U : M} (hU : Uᴴ * U = 1)
    (hΦ : ⇑Φ '' densities ι = densities ι) :
    ⇑(conjN Uᴴ ∘ₗ Φ) '' densities ι = densities ι := by
  change (⇑(conjN Uᴴ) ∘ ⇑Φ) '' densities ι = _
  rw [Set.image_comp, hΦ]
  exact conjN_onto (by rw [conjTranspose_conjTranspose, mul_eq_one_comm]; exact hU)

theorem jordan (hΦ : ⇑Φ '' densities ι = densities ι)
    {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Φ (A * B + B * A) = Φ A * Φ B + Φ B * Φ A := by
  have h := auto_square hΦ (ha.add hb)
  simp only [map_add, add_mul, mul_add, auto_square hΦ ha, auto_square hΦ hb] at h
  rw [map_add]
  exact add_right_cancel (add_left_cancel
    (show Φ A * Φ A + ((Φ (A * B) + Φ (B * A)) + Φ B * Φ B) =
          Φ A * Φ A + ((Φ A * Φ B + Φ B * Φ A) + Φ B * Φ B) by
      rw [add_comm (Φ (A * B)), add_comm (Φ A * Φ B)]
      simpa only [add_assoc] using h))

theorem sandwich (hΦ : ⇑Φ '' densities ι = densities ι)
    {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Φ (A * B * A) = Φ A * Φ B * Φ A := by
  have e (X Y : M) :
      X * (X * Y + Y * X) + (X * Y + Y * X) * X - (X * X * Y + Y * (X * X)) =
        X * Y * X + X * Y * X := by noncomm_ring
  have hab : (A * B + B * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      ha.eq, hb.eq, add_comm]
  have h := congrArg Φ (e A B)
  rw [map_sub, jordan hΦ ha hab, jordan hΦ ha hb,
    jordan hΦ (show (A * A).IsHermitian by simpa [sq] using ha.pow 2) hb,
    auto_square hΦ ha, e, map_add] at h
  ext i j
  have h' := congrArg (fun X : M => X i j) h
  simp only [Matrix.add_apply] at h'
  linear_combination -h' / 2

/-- Diagonal rank-one projectors. -/
def basisP (i : ι) : M := ketbra (Pi.single i 1) (Pi.single i 1)

omit [Fintype ι] in
theorem basisP_eq (i : ι) : basisP i = Matrix.single i i 1 := by
  ext j k
  simp [basisP, ketbra_apply, Pi.single_apply, Matrix.single_apply, eq_comm]
  split_ifs <;> simp_all
  grind

theorem basisP_hermitian (i : ι) : (basisP i).IsHermitian :=
  (ketbra_posSemidef _).isHermitian

theorem align_basis (hΦ : ⇑Φ '' densities ι = densities ι) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ i, conjN Uᴴ (Φ (basisP i)) = basisP i := by
  have hv : ∀ i j : ι, star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single j 1 =
      if i = j then 1 else 0 := by
    intro i j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨w, hw, he⟩ := auto_basis hΦ (fun i => Pi.single i 1) hv
  let U : M := Matrix.of fun i j => w j i
  have hu : Uᴴ * U = 1 := by
    ext i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hw i j
  refine ⟨U, hu, fun i => ?_⟩
  have hi : Φ (basisP i) = conjN U (basisP i) := by
    rw [basisP, he, conjN_ketbra, mulVec_single_one]
    rfl
  rw [hi, conjN_inv hu]

theorem keep_diag (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) {A : M} (ha : A.IsHermitian) (i : ι) :
    Φ A i i = A i i := by
  have h := auto_overlap_hermitian hΦ (basisP_hermitian i) ha
  rwa [hd, basisP_eq, trace_single_mul, trace_single_mul, one_smul, one_smul] at h

theorem keep_modulus (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) {A : M} (ha : A.IsHermitian) (i j : ι) :
    Φ A i j * star (Φ A i j) = A i j * star (A i j) := by
  have hB : (A * basisP j * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, ha.eq,
      (basisP_hermitian j).eq, Matrix.mul_assoc]
  have h := keep_diag hΦ hd hB i
  have e (X : M) (hx : X.IsHermitian) :
      (X * basisP j * X) i i = X i j * star (X i j) := by
    rw [hx.apply, basisP_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  rwa [sandwich hΦ ha (basisP_hermitian j), hd, e _ (auto_hermitian hΦ ha), e _ ha] at h


/-- The all-ones matrix is the unnormalized projector of a uniform superposition. -/
def uniformP (ι : Type*) : Matrix ι ι ℂ := ketbra (fun _ => 1) (fun _ => 1)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem uniformP_apply (i j : ι) : uniformP ι i j = 1 := by
  simp [uniformP, ketbra_apply]

theorem align_phases (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) :
    ∃ D : M, Dᴴ * D = 1 ∧ (∀ i, conjN Dᴴ (Φ (basisP i)) = basisP i) ∧
      conjN Dᴴ (Φ (uniformP ι)) = uniformP ι := by
  obtain ⟨w, hw⟩ := auto_maps_ketbra hΦ (fun _ => 1)
  change Φ (uniformP ι) = ketbra w w at hw
  have ht (i : ι) : w i * star (w i) = 1 := by
    have h := keep_diag hΦ hd (show (uniformP ι).IsHermitian from
      (ketbra_posSemidef _).isHermitian) i
    rwa [hw, ketbra_apply, uniformP_apply] at h
  let D := Matrix.diagonal w
  have hu : Dᴴ * D = 1 := by
    apply mul_eq_one_comm.mpr
    ext i j
    by_cases h : i = j
    · subst j
      simpa [D, diagonal_mul] using ht i
    · simp [D, h]
  refine ⟨D, hu, fun i => ?_, ?_⟩
  · have hi : conjN D (basisP i) = basisP i := by
      ext j k
      unfold D
      rw [conjN_apply, basisP_eq, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
        Pi.star_apply]
      by_cases hj : i = j
      · subst j
        by_cases hk : i = k
        · subst k; simpa using ht i
        · simp [hk]
      · simp [hj]
    rw [hd]
    conv_lhs => rw [← hi]
    rw [conjN_inv hu]
  · have he : Φ (uniformP ι) = conjN D (uniformP ι) := by
      rw [hw]
      ext i j
      simp [conjN_apply, D, diagonal_mul, mul_diagonal, ketbra_apply]
    rw [he, conjN_inv hu]

/-- The same matrix aligns all diagonal projectors and the uniform ray. -/
theorem aligned (hΦ : ⇑Φ '' densities ι = densities ι) :
    ∃ U : M, Uᴴ * U = 1 ∧ (∀ i, conjN Uᴴ (Φ (basisP i)) = basisP i) ∧
      conjN Uᴴ (Φ (uniformP ι)) = uniformP ι := by
  obtain ⟨V, hv, hd⟩ := align_basis hΦ
  obtain ⟨D, hu, h₁, h₂⟩ := align_phases (change_basis hv hΦ) hd
  refine ⟨V * D, ?_, fun i => ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Dᴴ, hv, mul_one, hu]
  · rw [conjTranspose_mul, conjN_mul]; exact h₁ i
  · rw [conjTranspose_mul, conjN_mul]; exact h₂

private theorem two_circles {z w : ℂ} (h : z * star z = w * star w)
    (h' : (z + 1) * star (z + 1) = (w + 1) * star (w + 1)) :
    z = w ∨ z = star w := by
  rw [star_add, star_add, star_one] at h'
  have he : z + star z = w + star w := by linear_combination h' - h
  have hz : (z - w) * (z - star w) = 0 := by linear_combination z * he - h
  simpa [sub_eq_zero] using mul_eq_zero.mp hz

private theorem entry_choice (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) (hu : Φ (uniformP ι) = uniformP ι)
    {A : M} (ha : A.IsHermitian) (i j : ι) :
    Φ A i j = A i j ∨ Φ A i j = star (A i j) := by
  refine two_circles (keep_modulus hΦ hd ha i j) ?_
  have h := keep_modulus hΦ hd
    (ha.add (show (uniformP ι).IsHermitian from (ketbra_posSemidef _).isHermitian)) i j
  rwa [map_add, hu, Matrix.add_apply, Matrix.add_apply, uniformP_apply] at h

/-- The probe for row i replaces just one amplitude of the uniform vector by i. -/
def probe (i : ι) : M :=
  let v : ι → ℂ := fun j => if i = j then Complex.I else 1
  ketbra v v

theorem probe_hermitian (i : ι) : (probe i).IsHermitian :=
  (ketbra_posSemidef _).isHermitian

omit [Fintype ι] in
theorem probe_entry {i j : ι} (h : i ≠ j) : probe i i j = Complex.I := by
  simp [probe, ketbra_apply, h]

private theorem row_uniform (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) (hu : Φ (uniformP ι) = uniformP ι)
    {i j k : ι} (hj : i ≠ j) (hk : i ≠ k) :
    Φ (probe i) i k = Φ (probe i) i j := by
  obtain ⟨w, hw⟩ := auto_maps_ketbra hΦ (fun l => if i = l then Complex.I else 1)
  change Φ (probe i) = ketbra w w at hw
  have entry (a b : ι) (ha : i ≠ a) (hb : i ≠ b) : w a * star (w b) = 1 := by
    have h := entry_choice hΦ hd hu (probe_hermitian i) a b
    rw [hw, ketbra_apply] at h
    simpa [probe, ketbra_apply, ha, hb] using h
  rw [hw, ketbra_apply, ketbra_apply]
  calc
    _ = (w i * star (w j)) * (w j * star (w k)) := by
      rw [← mul_assoc, mul_assoc (w i), mul_comm (star (w j)), entry j j hj hj, mul_one]
    _ = _ := by rw [entry j k hj hk, mul_one]


private theorem imag_ne : Complex.I ≠ star Complex.I := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

private theorem row_choice (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) (hu : Φ (uniformP ι) = uniformP ι) (i : ι) :
    (∀ A : M, A.IsHermitian → ∀ j, Φ A i j = A i j) ∨
    (∀ A : M, A.IsHermitian → ∀ j, Φ A i j = star (A i j)) := by
  by_cases hex : ∃ j, i ≠ j
  swap
  · left
    intro A ha j
    have hij : i = j := by by_contra h; exact hex ⟨j, h⟩
    subst j
    exact keep_diag hΦ hd ha i
  obtain ⟨j, hj⟩ := hex
  have hp := entry_choice hΦ hd hu (probe_hermitian i) i j
  rw [probe_entry hj] at hp
  have aux (A : M) (ha : A.IsHermitian) (k : ι) :=
    entry_choice hΦ hd hu (ha.add (probe_hermitian i)) i k
  rcases hp with hp | hp
  · left
    intro A ha k
    by_cases hk : i = k
    · subst k; exact keep_diag hΦ hd ha i
    have h := aux A ha k
    rw [map_add, Matrix.add_apply, Matrix.add_apply, row_uniform hΦ hd hu hj hk,
      hp, probe_entry hk, star_add] at h
    rcases h with h | h
    · exact add_right_cancel h
    rcases entry_choice hΦ hd hu ha i k with e | e
    · exact e
    rw [e] at h
    exact (imag_ne (add_left_cancel h)).elim
  · right
    intro A ha k
    by_cases hk : i = k
    · subst k; rw [keep_diag hΦ hd ha, ha.apply]
    have h := aux A ha k
    rw [map_add, Matrix.add_apply, Matrix.add_apply, row_uniform hΦ hd hu hj hk,
      hp, probe_entry hk, star_add] at h
    rcases h with h | h
    · rcases entry_choice hΦ hd hu ha i k with e | e
      · rw [e] at h
        exact (imag_ne (add_left_cancel h).symm).elim
      · exact e
    · exact add_right_cancel h

private theorem same_choice (hΦ : ⇑Φ '' densities ι = densities ι)
    (hd : ∀ i, Φ (basisP i) = basisP i) (hu : Φ (uniformP ι) = uniformP ι) :
    (∀ A : M, A.IsHermitian → Φ A = A) ∨ (∀ A : M, A.IsHermitian → Φ A = Aᵀ) := by
  by_cases h : ∀ i, ∀ A : M, A.IsHermitian → ∀ j, Φ A i j = A i j
  · exact Or.inl fun A ha => Matrix.ext fun i j => h i A ha j
  push Not at h
  obtain ⟨i, B, hb, k, hk⟩ := h
  have hi := (row_choice hΦ hd hu i).resolve_left fun e => hk (e B hb k)
  right
  intro A ha
  ext j l
  rw [transpose_apply, ← ha.apply l j]
  rcases row_choice hΦ hd hu j with hj | hj
  · by_cases hij : i = j
    · subst j; exact hi _ ha _
    have hp := probe_hermitian i
    have e := (auto_hermitian hΦ hp).apply i j
    rw [hj _ hp, hp.apply, hi _ hp, probe_entry hij] at e
    exact (imag_ne e).elim
  · exact hj _ ha _

/-- W2. A real-linear surjection on the densities acts on every Hermitian
matrix by a single unitary conjugation, possibly after transposition. -/
theorem eq_conj_or_conj_transpose (Φ : M →ₗ[ℝ] M)
    (hΦ : ⇑Φ '' densities ι = densities ι) :
    ∃ U : M, Uᴴ * U = 1 ∧
      ((∀ A : M, A.IsHermitian → Φ A = U * A * Uᴴ) ∨
       (∀ A : M, A.IsHermitian → Φ A = U * Aᵀ * Uᴴ)) := by
  obtain ⟨U, hU, hd, hu⟩ := aligned hΦ
  have h (A : M) : Φ A = conjN U ((conjN Uᴴ ∘ₗ Φ) A) := by
    rw [LinearMap.comp_apply, ← conjN_mul, mul_eq_one_comm.mp hU, conjN_one]
  refine ⟨U, hU, ?_⟩
  rcases same_choice (change_basis hU hΦ) hd hu with hh | hh
  · exact Or.inl fun A ha => (h A).trans (congrArg (conjN U) (hh A ha))
  · exact Or.inr fun A ha => (h A).trans (congrArg (conjN U) (hh A ha))

/-- The translation of an affine map is absorbed by the trace on states. -/
theorem affine_wigner (f : M →ᵃ[ℝ] M) (hf : ⇑f '' densities ι = densities ι) :
    ∃ U : M, Uᴴ * U = 1 ∧
      ((∀ A ∈ densities ι, f A = U * A * Uᴴ) ∨
       (∀ A ∈ densities ι, f A = U * Aᵀ * Uᴴ)) := by
  obtain ⟨U, hU, h⟩ := eq_conj_or_conj_transpose _ (linearize_onto hf)
  refine ⟨U, hU, ?_⟩
  rcases h with h | h
  · exact Or.inl fun A ha => (linearize_apply f ha.2).symm.trans (h A ha.1.isHermitian)
  · exact Or.inr fun A ha => (linearize_apply f ha.2).symm.trans (h A ha.1.isHermitian)

/-- A unitary conjugation cannot implement transposition in dimension at least two.
Test the imaginary commutator of two real symmetric matrices. -/
theorem conj_ne_conj_transpose [Nontrivial ι] {U V : M}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ¬ ∀ A : M, A.IsHermitian → U * A * Uᴴ = V * Aᵀ * Vᴴ := by
  intro h
  let W := Vᴴ * U
  have hw : Wᴴ * W = 1 := by
    rw [show W = Vᴴ * U from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, mul_eq_one_comm.mp hV, mul_one, hU]
  have ht (A : M) (ha : A.IsHermitian) : conjN W A = Aᵀ := by
    rw [show W = Vᴴ * U from rfl, conjN_mul, conjN_apply U, h A ha]
    exact conjN_inv hV _
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let P := basisP i
  let J := uniformP ι
  have hp : P.IsHermitian := basisP_hermitian i
  have hj : J.IsHermitian := (ketbra_posSemidef _).isHermitian
  have he : Pᵀ = P := by simp [P, basisP_eq]
  have hf : Jᵀ = J := by ext; simp [J]
  let K := Complex.I • (P * J - J * P)
  have hk : K.IsHermitian := by
    simp [K, IsHermitian, conjTranspose_smul, hp.eq, hj.eq]
    rw [← smul_neg, neg_sub]
  have hm (A B : M) : conjN W (A * B) = conjN W A * conjN W B := by
    simp only [conjN_apply]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hw, one_mul]
  have e := ht K hk
  have hc (X : M) : conjN W (Complex.I • X) = Complex.I • conjN W X := by
    rw [conjN_apply, Matrix.mul_smul, Matrix.smul_mul]; rfl
  unfold K at e
  rw [hc, map_sub, hm, hm, ht P hp, ht J hj, transpose_smul, transpose_sub,
    transpose_mul, transpose_mul, he, hf] at e
  have he' := congrArg (fun X : M => X i j) e
  simp [P, J, basisP_eq, mul_single_apply_of_ne _ _ _ _ _ hij.symm] at he'
  exact imag_ne (by simpa using he')

end
end Theory.KadisonWigner

