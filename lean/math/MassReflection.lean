import math.MassSingleton

/-!
# Moving a unit row within a mass block

A rank-one unitary sends x to y and fixes every coordinate on
which the two rows agree. This also constructs a unitary with any
prescribed probability row, including the boundary of the simplex.
-/
namespace Theory.MassBlocks
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkConvention
open scoped ComplexOrder
variable {n : ℕ} {m d : Fin n → ℝ} {i j : Fin n} {V W : Mat n}
abbrev Row (n : ℕ) := Fin n → ℂ

private theorem adjoint_inner (x y : Row n) :
    star (x ⬝ᵥ star y) = y ⬝ᵥ star x := by
  simp only [dotProduct,star_sum,Pi.star_apply,star_mul,star_star]

def reflection (x y : Row n) : Mat n :=
  1 - (x ⬝ᵥ star (x-y))⁻¹ • vecMulVec (star (x-y)) (x-y)

theorem move_row {x y : Row n} (e : x ⬝ᵥ star x = y ⬝ᵥ star y) :
    (reflection x y)ᴴ * reflection x y = 1 ∧ x ᵥ* reflection x y = y := by
  by_cases he : x = y
  · subst y
    simp [reflection]
  let w := x - y
  let a := x ⬝ᵥ star w
  have hw : w ⬝ᵥ star w = a + star a := by
    unfold a w
    rw [adjoint_inner,star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      sub_dotProduct,e]
    abel
  have ha : a ≠ 0 := by
    intro h
    rw [h,star_zero,add_zero,dotProduct_comm] at hw
    exact he (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hw))
  change (1 - a⁻¹ • vecMulVec (star w) w)ᴴ * (1 - a⁻¹ • vecMulVec (star w) w) = 1 ∧
    x ᵥ* (1 - a⁻¹ • vecMulVec (star w) w) = y
  constructor
  · have hs : star a ≠ 0 := star_ne_zero.mpr ha
    have hq : (star a)⁻¹ * (a⁻¹ * (a + star a)) = a⁻¹ + (star a)⁻¹ := by
      field_simp
      ring
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,conjTranspose_vecMulVec,
      star_star,star_inv₀,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,vecMulVec_smul,hw,
      smul_smul a⁻¹,smul_smul,hq,add_smul]
    abel
  · rw [vecMul_sub,vecMul_one,vecMul_smul,vecMul_vecMulVec,
      show x ⬝ᵥ star w = a from rfl,smul_smul,inv_mul_cancel₀ ha,one_smul]
    exact sub_sub_cancel _ _

theorem reflection_block (hr : Rest d j) {x y : Row n} (e : x ⬝ᵥ star x = y ⬝ᵥ star y)
    (h : x j = y j) : Rotation d (reflection x y) := by
  refine ⟨(move_row e).1,?_⟩
  intro k l hkl
  have hn := ne_of_apply_ne d hkl
  simp only [reflection,Matrix.sub_apply,one_apply_ne hn,Matrix.smul_apply,vecMulVec_apply,
    Pi.star_apply,Pi.sub_apply]
  by_cases hk : k = j
  · simp [hk,h]
  · have hl : l = j := Classical.byContradiction fun h' => hkl (hr k l hk h')
    simp [hl,h]

theorem unit_row (hv : Vᴴ*V = 1) (i : Fin n) : V.row i ⬝ᵥ star (V.row i) = 1 := by
  have e := congrArg (fun A : Mat n => A i i) (mul_eq_one_comm.mp hv)
  simpa only [dotProduct,row_apply,Pi.star_apply,Matrix.mul_apply,conjTranspose_apply,
    one_apply_eq] using e

theorem realize (i : Fin n) (p : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) : ∃ V : Mat n, Vᴴ*V = 1 ∧ ∀ k, ‖V i k‖^2 = p k := by
  let y : Row n := fun k => Real.sqrt (p k)
  have hy : y ⬝ᵥ star y = 1 := by
    simp only [dotProduct,y,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
      ← sq,← Complex.ofReal_pow,Real.sq_sqrt (hp _)]
    exact_mod_cast hs
  let x := (1 : Mat n).row i
  obtain ⟨hu,he⟩ := move_row (x := x) ((unit_row (V := 1) (by simp) i).trans hy.symm)
  refine ⟨_,hu,?_⟩
  change ((1 : Mat n) * reflection x y).row i = y at he
  rw [Matrix.one_mul] at he
  intro k
  change ‖(reflection x y).row i k‖ ^ 2 = p k
  rw [he]
  simp [y,Real.sq_sqrt (hp k)]

theorem right_change (V : Mat n) {U : Mat n} (hu : Rotation d U) :
    Equivalent m d V (V * U) := ⟨_,_,Rotation.identity,hu,by rw [Matrix.one_mul]⟩

theorem align_entry (hr : Rest m i) (hs : Rest d j) (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1)
    (h : V i j = W i j) : Equivalent m d V W := by
  let R := reflection (V.row i) (W.row i)
  have e := (unit_row hv i).trans (unit_row hw i).symm
  have r : Rotation d R := reflection_block hs e h
  apply (right_change V r).trans
  apply row_criterion hr (product hv r.unitary) hw
  intro k
  exact congrArg norm (congrFun (move_row e).2 k)

theorem two_blocks (hi : Isolated m i) (hj : Isolated d j) (hr : Rest m i) (hs : Rest d j)
    (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1) :
    Equivalent m d V W ↔ ‖V i j‖ = ‖W i j‖ := by
  refine ⟨modulus hi hj,fun h => ?_⟩
  let p (k : Fin n) := adjust (V i k)
  let q (k : Fin n) := adjust (W i k)
  have hp : Rotation d (diagonal p) := Rotation.phase fun _ => unit _
  have hq : Rotation d (diagonal q) := Rotation.phase fun _ => unit _
  apply (right_change V hp).trans
  refine Equivalent.trans ?_ (right_change W hq).symm
  apply align_entry hr hs (product hv hp.unitary) (product hw hq.unitary)
  rw [mul_diagonal,mul_diagonal]
  exact (align _).trans ((congrArg Complex.ofReal h).trans (align _).symm)

end
end Theory.MassBlocks
