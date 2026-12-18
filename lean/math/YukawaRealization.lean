import math.YukawaSimple

/-!
# Prescribing a left mixing basis independently of a simple positive spectrum
-/
namespace Theory.FamilyMixing
noncomputable section
open Matrix YukawaSpectrum MassRephasing
open scoped ComplexConjugate ComplexOrder

/-- One sector includes both the Yukawa matrix and actual singular bases.
Mass labels always refer to the library's singular-value ordering. -/
structure Sector (n : ℕ) where
  Y : Mat n
  nonsingular : Y.det ≠ 0
  simple : Function.Injective (singular Y)
  bases : BasisPair Y

variable {n : ℕ}

def diagY (a : Fin n → ℝ) : Mat n := diagonal (fun i => (a i : ℂ))

theorem regular {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) : (diagY a).det ≠ 0 := by
  rw [diagY, det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  exact_mod_cast (ha i).ne'

theorem row_ne_zero {U : Mat n} (hu : Uᴴ * U = 1) (i : Fin n) : ∃ j, U i j ≠ 0 := by
  by_contra! h
  have e := congrArg (fun A : Mat n => A i i) (mul_eq_one_comm.mp hu)
  simp [Matrix.mul_apply,h] at e

/-- The prescribed values really are the singular spectrum, up to its
canonical enumeration. No choice of ordering for the SVD is assumed. -/
theorem diag_singular {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.Injective a) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, singular (diagY a) i = a (e i) := by
  obtain ⟨b⟩ := svd (diagY a)
  choose f hf using row_ne_zero b.left
  have es (i : Fin n) : singular (diagY a) (f i) = a i := by
    have h := congrArg (fun A : Mat n => A i (f i)) (eigen b)
    have d : diagY a * (diagY a)ᴴ = diagonal (fun i => (a i : ℂ)^2) := by
      simp [diagY, diagonal_conjTranspose, diagonal_mul_diagonal, sq]
    rw [d] at h
    simp only [diagonal_mul, mul_diagonal] at h
    rw [mul_comm] at h
    have he := mul_left_cancel₀ (hf i) h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at he
    have hh : 0 ≤ singular (diagY a) (f i) := Real.sqrt_nonneg _
    nlinarith [ha i]
  have fi : Function.Injective f := by
    intro i j h
    apply hs
    rw [← es i, ← es j, h]
  let e := Equiv.ofBijective f fi.bijective_of_finite
  refine ⟨e.symm, fun i => ?_⟩
  simpa [show f = ⇑e from rfl] using es (e.symm i)

theorem singular_of_gram {Y Z : Mat n} (h : Yᴴ * Y = Zᴴ * Z) : singular Y = singular Z := by
  have e := ((posSemidef_conjTranspose_mul_self Y).isHermitian.eigenvalues_eq_eigenvalues_iff
    (posSemidef_conjTranspose_mul_self Z).isHermitian).mpr (congrArg charpoly h)
  funext i
  exact congrArg Real.sqrt (congrFun e i)
/-- Change only the left singular basis. The Gram matrix on the
right-handed space, including its multiplicities, is unchanged. -/
theorem prescribe_left {Y U : Mat n} (hy : Y.det ≠ 0) (hs : Function.Injective (singular Y))
    (hu : Uᴴ * U = 1) :
    ∃ s : Sector n, s.bases.L = U ∧ singular s.Y = singular Y := by
  obtain ⟨b⟩ := svd Y
  let W := U * b.Lᴴ
  let Z := W * Y
  have hw : Wᴴ * W = 1 :=
    product hu (by rw [conjTranspose_conjTranspose, mul_eq_one_comm.mp b.left])
  have hz : Z.det ≠ 0 := by
    rw [show Z = W * Y from rfl, det_mul]
    exact mul_ne_zero (det_ne_zero_of_left_inverse hw) hy
  have he : singular Z = singular Y := by
    apply singular_of_gram
    rw [show Z = W * Y from rfl, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Yᴴ, hw, Matrix.mul_one]
  have hd : Uᴴ * Z * b.R = diagonal (fun i => (singular Z i : ℂ)) := by
    rw [he, ← b.diag]
    simp only [Z, W, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  exact ⟨⟨Z,hz,he.symm ▸ hs,⟨U,b.R,hu,b.right,hd⟩⟩,rfl,he⟩

theorem realize {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.Injective a)
    {U : Mat n} (hu : Uᴴ * U = 1) :
    ∃ s : Sector n, s.bases.L = U ∧
      ∃ e : Equiv.Perm (Fin n), ∀ i, singular s.Y i = a (e i) := by
  obtain ⟨e,he⟩ := diag_singular ha hs
  have hi : Function.Injective (singular (diagY a)) := by
    intro i j h
    rw [he, he] at h
    exact e.injective (hs h)
  obtain ⟨s,u,h⟩ := prescribe_left (regular ha) hi hu
  exact ⟨s,u,e,fun i => (congrFun h i).trans (he i)⟩

theorem arbitrary_left {U : Mat n} (hu : Uᴴ * U = 1) : ∃ s : Sector n, s.bases.L = U := by
  let a (i : Fin n) : ℝ := i.val + 1
  have ha (i) : 0 < a i := by unfold a; positivity
  have hs : Function.Injective a := by
    intro i j h
    simp only [a, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  obtain ⟨s,h,_⟩ := realize ha hs hu
  exact ⟨s,h⟩

/-- Both sectors use the same positive scalar in the mass formula. -/
theorem common_scale (u d : Sector n) {v : ℝ} (hv : 0 < v) :
    u.bases.Lᴴ * (((v/Real.sqrt 2 : ℝ) : ℂ) • u.Y) * u.bases.R =
        diagonal (fun i => (mass v u.Y i : ℂ)) ∧
    d.bases.Lᴴ * (((v/Real.sqrt 2 : ℝ) : ℂ) • d.Y) * d.bases.R =
        diagonal (fun i => (mass v d.Y i : ℂ)) :=
  ⟨(fermions v hv.le _ u.bases).2, (fermions v hv.le _ d.bases).2⟩


end
end Theory.FamilyMixing
