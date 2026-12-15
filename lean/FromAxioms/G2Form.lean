import FromAxioms.SphereThree

/-!
# Pole turns from the exceptional three-form

The stabilizer is defined by equations in seven real coordinates. We check
the inclusion needed for the exceptional case in any orthogonal frame.
`SphereRecovery.higher_sphere_classification` supplies the classification
used in the deduction of pole turns.
-/

namespace FromAxioms.G2Form
open Matrix ThreeDimensions Turns Set
open scoped Kronecker

noncomputable section

local notation "J" => Fin 2 × Fin 3
local notation "V" => Coord 6 → ℝ
local notation "Z" => Fin 3 → ℂ
local notation "M" => Matrix (Coord 6) (Coord 6) ℝ
local notation "U₃" => Matrix (Fin 3) (Fin 3) ℂ

def idx : Fin 6 ≃ J := (finProdFinEquiv (m := 2) (n := 3)).symm

def part (x : V) (i : J) := x (Sum.inr (idx.symm i))

def pack (v : J → ℝ) : Z := fun i => ⟨v (0, i), -v (1, i)⟩

def z (x : V) : Z := pack (part x)

def t (x : V) : ℝ := x (Sum.inl ())

def extend (U : U₃) : M := aboutPole ((realify U).submatrix idx idx)

theorem pack_realify (U : U₃) (v : J → ℝ) :
    pack (realify U *ᵥ v) = U *ᵥ pack v := by
  funext i; apply Complex.ext <;>
    simp [pack, realify, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Complex.re_sum, Complex.im_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]

theorem t_extend (U : U₃) (x : V) : t (extend U *ᵥ x) = t x := by
  simp [extend, aboutPole, t, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem z_extend (U : U₃) (x : V) : z (extend U *ᵥ x) = U *ᵥ z x := by
  unfold z
  rw [← pack_realify]
  congr 1
  funext i
  simp [part, extend, aboutPole, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simpa using Equiv.sum_comp idx (fun j => realify U i j * x (Sum.inr (idx.symm j)))

theorem z_inner (x y : V) : (star (z x) ⬝ᵥ z y).re + t x * t y = x ⬝ᵥ y := by
  have h := Equiv.sum_comp idx.symm (fun i => x (Sum.inr i) * y (Sum.inr i))
  conv_rhs => rw [dotProduct, Fintype.sum_sum_type, ← h]
  simp [z, pack, t, part, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.re_sum, Finset.sum_add_distrib, add_comm]

theorem unitary_inner {U : U₃} (hu : Uᴴ * U = 1) (v w : Z) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

def volume (a b c : Z) := (Matrix.of ![a,b,c]).det

theorem volume_mul (U : U₃) (a b c : Z) :
    volume (U *ᵥ a) (U *ᵥ b) (U *ᵥ c) = volume a b c * U.det := by
  have he : Matrix.of ![U *ᵥ a,U *ᵥ b,U *ᵥ c] = Matrix.of ![a,b,c] * Uᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [volume, he, Matrix.det_mul, Matrix.det_transpose, volume]

/-- The exceptional three-form on ℝ ⊕ ℂ³, in the sign convention of realify. -/
def phi (x y w : V) : ℝ :=
  t x * (star (z y) ⬝ᵥ z w).im + t y * (star (z w) ⬝ᵥ z x).im +
  t w * (star (z x) ⬝ᵥ z y).im + (volume (z x) (z y) (z w)).re

def stabilizer : Set M :=
  {g | gᵀ * g = 1 ∧ ∀ x y w, phi (g *ᵥ x) (g *ᵥ y) (g *ᵥ w) = phi x y w}

theorem extend_mem {U : U₃} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    extend U ∈ stabilizer := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have he : Uᴴ * U = 1 := mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hu)
  refine ⟨?_, ?_⟩
  · have hi (x y : V) : (extend U *ᵥ x) ⬝ᵥ (extend U *ᵥ y) = x ⬝ᵥ y := by
      rw [← z_inner, z_extend, z_extend, unitary_inner he, t_extend, t_extend, z_inner]
    ext i j
    have h := hi (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  · intro x y w
    simp only [phi, t_extend, z_extend, unitary_inner he, volume_mul, hd, mul_one]

theorem one_mem_stabilizer : (1 : M) ∈ stabilizer := by simp [stabilizer]

theorem mul_mem_stabilizer {A B : M} (ha : A ∈ stabilizer) (hb : B ∈ stabilizer) :
    A * B ∈ stabilizer := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ha.1,
      Matrix.one_mul, hb.1]
  · intro x y w
    simp only [← Matrix.mulVec_mulVec, ha.2, hb.2]

theorem transpose_mem_stabilizer {A : M} (ha : A ∈ stabilizer) : Aᵀ ∈ stabilizer := by
  have he := mul_eq_one_comm.mp ha.1
  refine ⟨by rw [Matrix.transpose_transpose, he], ?_⟩
  intro x y w
  have h := ha.2 (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) (Aᵀ *ᵥ w)
  simpa only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] using h.symm

theorem closed_stabilizer : IsClosed stabilizer := by
  simp only [stabilizer, ofPred_and, ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_const).inter ?_
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun w => ?_
  apply isClosed_eq _ continuous_const
  have hz (v : V) : Continuous fun A : M => z (A *ᵥ v) := by
    apply continuous_pi
    intro i
    simp only [z, pack, part, Complex.mk_eq_add_mul_I]
    fun_prop
  have hv : Continuous fun A : M => volume (z (A *ᵥ x)) (z (A *ᵥ y)) (z (A *ᵥ w)) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    fin_cases i
    · exact (continuous_apply j).comp (hz x)
    · exact (continuous_apply j).comp (hz y)
    · exact (continuous_apply j).comp (hz w)
  unfold phi t
  fun_prop

/-- A pole-fixing orthogonal change of frame is block diagonal. -/
theorem pole_frame {A : M} (ha : Aᵀ * A = 1) (hp : A *ᵥ pole 6 = pole 6) :
    ∃ P : Matrix (Fin 6) (Fin 6) ℝ, Pᵀ * P = 1 ∧ A = aboutPole P := by
  have hc (i) : A i (Sum.inl ()) = pole 6 i := by rw [← mulVec_pole A i, hp]
  have hr (i) : A (Sum.inl ()) i = pole 6 i := by
    have h : Aᵀ *ᵥ pole 6 = pole 6 := by
      conv_lhs => rw [← hp]
      rw [Matrix.mulVec_mulVec, ha, Matrix.one_mulVec]
    simpa only [mulVec_pole, Matrix.transpose_apply] using congrFun h i
  have he : A = aboutPole A.toBlocks₂₂ := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simpa [aboutPole, pole] using hc (Sum.inl ())
    · simpa [aboutPole, pole] using hr (Sum.inr j)
    · simpa [aboutPole, pole] using hc (Sum.inr i)
    · simp [aboutPole, Matrix.toBlocks₂₂]
  refine ⟨_, ?_, he⟩
  rw [he, aboutPole_transpose, aboutPole, aboutPole, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at ha
  simpa using (Matrix.fromBlocks_inj.mp ha).2.2.2

/-- Transitivity moves the distinguished axis of the three-form to our pole.
Conjugation then gives every special unitary turn in that frame. -/
theorem exceptional_turns {𝒢 : Set M} (h : TransitiveRotations 𝒢)
    (O : M) (ho : Oᵀ * O = 1) (hc : ∀ A ∈ stabilizer, O * A * Oᵀ ∈ 𝒢) :
    ∃ P : Matrix (Fin 6) (Fin 6) ℝ, Pᵀ * P = 1 ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
        aboutPole (P * (realify U).submatrix idx idx * Pᵀ) ∈ 𝒢 := by
  have hv : (O *ᵥ pole 6) ⬝ᵥ (O *ᵥ pole 6) = 1 := by
    rw [orthogonal_dotProduct ho, pole_dotProduct_pole]
  obtain ⟨B, hB, hp⟩ := h.transitive _ _ hv pole_dotProduct_pole
  rw [Matrix.mulVec_mulVec] at hp
  have he : (B * O)ᵀ * (B * O) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
      rotation_transpose_mul (h.rotations hB), Matrix.one_mul, ho]
  obtain ⟨P, hP, hframe⟩ := pole_frame he hp
  refine ⟨P, hP, fun U hU => ?_⟩
  have hm : B * O * extend U * (B * O)ᵀ ∈ 𝒢 := by
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      h.mul_mem _ (h.mul_mem _ hB _ (hc _ (extend_mem hU))) _ (h.transpose_mem _ hB)
  rw [hframe, aboutPole_transpose, extend, aboutPole, aboutPole, aboutPole,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hm
  simpa [aboutPole] using hm


/-- Negating all six transverse directions preserves orientation but reverses
the volume term of the exceptional form. -/
theorem stabilizer_ne_rotations :
    stabilizer ≠ (Matrix.specialOrthogonalGroup (Coord 6) ℝ : Set M) := by
  let e (j : Fin 3) : V :=
    Sum.elim (fun _ => 0) fun i => if idx i = (0, j) then 1 else 0
  have he (j) : z (e j) = Pi.single j 1 := by
    funext i
    simp [z, pack, part, e, Pi.single_apply]
    split <;> rfl
  have hv : volume (z (e 0)) (z (e 1)) (z (e 2)) = 1 := by
    rw [he, he, he, volume]
    have hi : Matrix.of ![Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1, Pi.single 2 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hi, Matrix.det_one]
  have hu : extend (-1) = aboutPole (-1) := by
    unfold extend
    have hu' : realify (-1) = -1 := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [realify, Matrix.one_apply, Prod.ext_iff]
      split_ifs <;> simp_all
    rw [hu', Matrix.submatrix_neg]; simp
  have hd : (-1 : Matrix (Fin 6) (Fin 6) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ := by
    rw [mem_rotations_iff]
    norm_num [Matrix.det_neg]
  intro h
  have hs : extend (-1) ∈ stabilizer := by rw [h, hu]; exact aboutPole_mem_rotations hd
  have hh := hs.2 (e 0) (e 1) (e 2)
  simp only [phi, t_extend, z_extend, volume_mul, hv, Matrix.det_neg, Matrix.det_one] at hh
  norm_num [t, e] at hh

end
end FromAxioms.G2Form

namespace FromAxioms.G2Form
open Matrix ThreeDimensions Turns Set
noncomputable section

/-- Classification in odd ambient dimension at least five, proved in
`SphereRecovery.higher_sphere_classification`. -/
def HigherSphereClassification : Prop :=
  (∀ n, Even n → 4 ≤ n → n ≠ 6 → ∀ 𝒢 : Set (Matrix (Coord n) (Coord n) ℝ),
    TransitiveRotations 𝒢 → 𝒢 = Matrix.specialOrthogonalGroup (Coord n) ℝ) ∧
  ∀ 𝒢 : Set (Matrix (Coord 6) (Coord 6) ℝ), TransitiveRotations 𝒢 →
    𝒢 = Matrix.specialOrthogonalGroup (Coord 6) ℝ ∨
      ∃ O : Matrix (Coord 6) (Coord 6) ℝ, Oᵀ * O = 1 ∧ 𝒢 = (fun g => O * g * Oᵀ) '' stabilizer

theorem turnsFromTransitivity_of_classification (hc : HigherSphereClassification) :
    TurnsFromTransitivity := by
  intro n 𝒢 hn h
  by_cases h6 : n = 6
  · subst n
    rcases hc.2 _ h with he | ⟨O, ho, he⟩
    · exact Or.inl (fun _ hR => he.symm.subset (aboutPole_mem_rotations hR))
    obtain ⟨P, hP, hU⟩ := exceptional_turns h O ho (fun g hg => he.symm.subset ⟨g,hg,rfl⟩)
    exact Or.inr ⟨idx, P, hP, hU⟩
  left
  intro R hR
  by_cases h0 : n = 0
  · subst n
    have hr : R = 1 := by ext i; exact Fin.elim0 i
    rw [hr, aboutPole, Matrix.fromBlocks_one]
    exact h.one_mem
  by_cases h2 : n = 2
  · subst n
    exact SphereThree.all_pole_turns h hR
  have h4 : 4 ≤ n := by obtain ⟨k,hk⟩ := hn; omega
  exact (hc.1 n hn h4 h6 _ h).symm.subset (aboutPole_mem_rotations hR)

end
end FromAxioms.G2Form
