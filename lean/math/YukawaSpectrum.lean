import Mathlib
import math.Irreducible

/-!
# Fermion masses for arbitrary complex Yukawa matrices

Extend the isometry between column spaces with equal Gram matrices.
This includes zero and repeated singular values and uses no inverse
of a Yukawa matrix.
-/
namespace Theory.YukawaSpectrum
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexOrder
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n : ℕ}

theorem extend {A B : Vec n →ₗ[ℂ] Vec n} (h : ∀ x, ‖A x‖ = ‖B x‖) :
    ∃ U : Vec n →ₗᵢ[ℂ] Vec n, ∀ x, U (A x) = B x := by
  obtain ⟨T,hT⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have hr (y : LinearMap.range A) : A (T y) = y :=
    congrArg Subtype.val (DFunLike.congr_fun hT y)
  let u : LinearMap.range A →ₗᵢ[ℂ] Vec n :=
    { toLinearMap := B.comp T
      norm_map' := fun y => by
        change ‖B (T y)‖ = _
        rw [← h,hr]
        rfl }
  refine ⟨u.extend,fun x => ?_⟩
  refine (u.extend_apply (A.rangeRestrict x)).trans ?_
  change B (T (A.rangeRestrict x)) = B x
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,← h,map_sub,hr]
  simp

theorem comp (A B : Mat n) (v : Vec n) :
    toEuclideanLin (A*B) v = toEuclideanLin A (toEuclideanLin B v) := by
  unfold toEuclideanLin
  rw [toLpLin_apply,toLpLin_apply,toLpLin_apply,
    WithLp.ofLp_toLp,mulVec_mulVec]

theorem unitary_matrix (U : Vec n →ₗᵢ[ℂ] Vec n) :
    let M := (toEuclideanLin.symm U.toLinearMap : Mat n)
    Mᴴ * M = 1 := by
  intro M
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  rw [comp,toEuclideanLin_conjTranspose_eq_adjoint,show toEuclideanLin M = U.toLinearMap
    from LinearEquiv.apply_symm_apply ..]
  apply ext_inner_left ℂ
  intro w
  rw [LinearMap.adjoint_inner_right,toEuclideanLin,toLpLin_apply,one_mulVec,WithLp.toLp_ofLp]
  exact U.inner_map_map w v

theorem gram {A B : Mat n} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Mat n, Uᴴ * U = 1 ∧ U * A = B := by
  have he (x : Vec n) : ‖toEuclideanLin A x‖ = ‖toEuclideanLin B x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint,← toEuclideanLin_conjTranspose_eq_adjoint,
      ← comp,← comp,h]
  obtain ⟨u,hu⟩ := extend he
  refine ⟨_,unitary_matrix u,toEuclideanLin.injective (LinearMap.ext fun x => ?_)⟩
  rw [comp,LinearEquiv.apply_symm_apply]
  exact hu x

def singular (Y : Mat n) (i : Fin n) :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self Y).isHermitian.eigenvalues i)

structure BasisPair (Y : Mat n) where
  L : Mat n
  R : Mat n
  left : Lᴴ * L = 1
  right : Rᴴ * R = 1
  diag : Lᴴ * Y * R = diagonal (fun i => (singular Y i : ℂ))

theorem svd (Y : Mat n) : Nonempty (BasisPair Y) := by
  let h := (posSemidef_conjTranspose_mul_self Y).isHermitian
  let V : Mat n := h.eigenvectorUnitary
  let D : Mat n := diagonal (fun i => (singular Y i : ℂ))
  have hd : Dᴴ * D = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [show D = _ from rfl,diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,singular,
      ← sq,← Complex.ofReal_pow,Real.sq_sqrt ((posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i)]
    rfl
  have hg : Dᴴ * D = (Y*V)ᴴ * (Y*V) := by
    rw [hd,← h.conjStarAlgAut_star_eigenvectorUnitary,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc Vᴴ,Unitary.conjStarAlgAut_star_apply]
    rfl
  obtain ⟨U,hU,hg'⟩ := gram hg
  refine ⟨⟨U,V,hU,h.eigenvectorUnitary.property.1,?_⟩⟩
  rw [Matrix.mul_assoc,← hg',← Matrix.mul_assoc,hU,Matrix.one_mul]

def mass (v : ℝ) (Y : Mat n) (i : Fin n) : ℝ := v / Real.sqrt 2 * singular Y i

theorem fermions (v : ℝ) (hv : 0 ≤ v) (Y : Mat n) (b : BasisPair Y) :
    (∀ i, 0 ≤ mass v Y i) ∧
    b.Lᴴ * (((v / Real.sqrt 2 : ℝ) : ℂ) • Y) * b.R =
      diagonal (fun i => (mass v Y i : ℂ)) := by
  refine ⟨fun i => mul_nonneg (by positivity) (Real.sqrt_nonneg _),?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,b.diag]
  ext i j
  by_cases hij : i = j <;> simp [hij,mass]

variable {Y Z : Mat n} (u : BasisPair Y) (d : BasisPair Z)

/-- In the charged current the generation identity joins two distinct
left bases. The neutral current uses the same basis on both legs. -/
def mixing := u.Lᴴ * d.L

theorem currents :
    u.Lᴴ * 1 * u.L = 1 ∧ d.Lᴴ * 1 * d.L = 1 ∧ u.Lᴴ * 1 * d.L = mixing u d ∧
      (mixing u d)ᴴ * mixing u d = 1 := by
  simp only [Matrix.mul_one,u.left,d.left,mixing,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ u.L,mul_eq_one_comm.mp u.left,
    Matrix.mul_one,d.left]
  simp

end
end Theory.YukawaSpectrum
