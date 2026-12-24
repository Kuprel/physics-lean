import math.TraceMatrix
import math.WilsonPolar

/-!
# The nearest unitary matrix in the normalised norms

The unitary matrix w which is nearest to M is the unitary factor of the polar decomposition: w*M is positive
semidefinite (`best_polar`). Hence the distance of w from 1 is at most three times the distance of M from 1,
in each of the norms `level n` (`near_level`). The constant does not depend on the size of the matrices.
-/

set_option autoImplicit false

namespace Theory.WilsonPolarSize
open Theory.TraceMatrix Theory.WilsonCayley Theory.WilsonPolar Theory.WilsonFrobenius
open scoped Matrix ComplexOrder
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A matrix is positive semidefinite if all its quadratic values are nonnegative real numbers. -/
theorem semidef_of_values {A : Matrix N N ℂ} (h : ∀ x : N → ℂ, 0 ≤ star x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff,LinearMap.isPositive_iff_complex]
  intro x
  have e : inner ℂ (A.toEuclideanLin x) x = star (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) := by
    rw [← inner_conj_symm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  obtain ⟨p,q⟩ := Complex.le_def.mp (h x.ofLp)
  rw [e]
  refine ⟨Complex.ext (by simp) ?_,?_⟩
  · simp [← q]
  · simpa using p

/-- The unitary matrix which multiplies the vector x by z and fixes the orthogonal complement. -/
theorem turn_unitary {x : N → ℂ} {r : ℝ} (hr : star x ⬝ᵥ x = r) (r0 : r ≠ 0) {z : ℂ}
    (hz : star z * z = 1) :
    1 + ((z - 1) / r) • Matrix.vecMulVec x (star x) ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_vecMulVec,Matrix.conjTranspose_one,star_star]
  have q : Matrix.vecMulVec x (star x) * Matrix.vecMulVec x (star x) =
      (r:ℂ) • Matrix.vecMulVec x (star x) := by
    rw [Matrix.vecMulVec_mul_vecMulVec,hr,Matrix.vecMulVec_smul]
  rw [add_mul,mul_add,mul_add,smul_mul_smul_comm,q,smul_smul,one_mul,one_mul,mul_one,add_assoc,← add_smul,
    ← add_smul]
  have r1 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
  have c : (z - 1) / r + (star ((z - 1) / r) + star ((z - 1) / r) * ((z - 1) / r) * r) = 0 := by
    have e : star ((z - 1) / (r:ℂ)) = (star z - 1) / r := by simp
    rw [e]
    field_simp
    linear_combination hz
  rw [c,zero_smul,add_zero]

open scoped Matrix.Norms.Frobenius in
/-- The nearest unitary matrix is the unitary factor of the polar decomposition. We compare w with w V, where
V multiplies one vector x by a number of modulus one. So x* w* M x is a nonnegative number for every x. -/
theorem best_polar {M : Matrix N N ℂ} {w : Uni N} (h : Best M w) : ((w : Matrix N N ℂ)ᴴ * M).PosSemidef := by
  refine semidef_of_values fun x => ?_
  set A := (w : Matrix N N ℂ)ᴴ * M with hA
  set a := star x ⬝ᵥ (A *ᵥ x) with ha
  by_cases x0 : x = 0
  · simp [ha,x0]
  by_cases a0 : a = 0
  · rw [a0]
  have p : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr x0
  obtain ⟨p1,p2⟩ := Complex.lt_def.mp p
  have hr : star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℂ) := Complex.ext (by simp) (by simpa using p2.symm)
  set r := (star x ⬝ᵥ x).re
  have r0 : 0 < r := p1
  have n0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a0)
  have sq : star a * a = (‖a‖ : ℂ)^2 := Complex.conj_mul' a
  have hz : star (a / ‖a‖) * (a / ‖a‖) = 1 := by
    rw [star_div₀,show star (‖a‖ : ℂ) = ‖a‖ from Complex.conj_ofReal _,div_mul_div_comm,sq,← pow_two,
      div_self (pow_ne_zero 2 n0)]
  have b := Peak.le h (w * ⟨_,turn_unitary hr r0.ne' hz⟩)
  have t : (Matrix.vecMulVec x (star x) * A).trace = a := by
    rw [Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have e : star ((a / ‖a‖ - 1) / r) * a = ((‖a‖ - a.re) / r : ℝ) - ((a.im / r : ℝ) : ℂ) * Complex.I := by
    have r1 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0.ne'
    have e1 : star ((a / ‖a‖ - 1) / (r:ℂ)) = (star a / ‖a‖ - 1) / r := by simp
    have e2 : a = a.re + a.im * Complex.I := (Complex.re_add_im a).symm
    rw [e1,div_mul_eq_mul_div,sub_mul,div_mul_eq_mul_div,sq,one_mul,pow_two,mul_div_cancel_right₀ _ n0]
    push_cast
    linear_combination (-(1 / (r:ℂ))) * e2
  rw [inner_def,inner_def,Submonoid.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,← hA] at b
  dsimp only at b
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_vecMulVec,star_star,add_mul,one_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,t,Complex.add_re,smul_eq_mul,e] at b
  have b1 : (‖a‖ - a.re) / r ≤ 0 := by simpa using b
  have b2 : ‖a‖ - a.re ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg b1 r0.le
    rwa [div_mul_cancel₀ _ r0.ne'] at this
  have b3 : a.re = ‖a‖ := le_antisymm (Complex.re_le_norm a) (sub_nonpos.mp b2)
  exact Complex.re_eq_norm.mp b3

section
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- A matrix between 0 and 1 is a contraction. -/
theorem top_le_one {A : Matrix N N ℂ} (h : A.PosSemidef) (k : (1 - A).PosSemidef) : top A ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg A (Matrix.nonneg_iff_posSemidef.mpr h)).mpr (Matrix.le_iff.mpr k)

end

/-- For P ≥ 0 the matrices (P+1)⁻¹ and (P+1)⁻¹ P are contractions. -/
theorem inverse_bounds {P : Matrix N N ℂ} (h : P.PosSemidef) :
    ∃ R : Matrix N N ℂ, R * (P + 1) = 1 ∧ top R ≤ 1 ∧ top (R * P) ≤ 1 := by
  have d : (P + 1).PosDef := Matrix.PosDef.posSemidef_add h Matrix.PosDef.one
  have u : IsUnit (P + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp d.isUnit
  have l : (P + 1)⁻¹ * (P + 1) = 1 := Matrix.nonsing_inv_mul _ u
  have m : (P + 1) * (P + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ u
  have p : (P + 1)⁻¹.PosSemidef := d.inv.posSemidef
  have a : (P + 1)⁻¹ * P = 1 - (P + 1)⁻¹ := by
    rw [mul_add,mul_one] at l
    exact eq_sub_of_add_eq l
  have q : ((P + 1)⁻¹ * P).PosSemidef := by
    have k := (h.add (h.pow 2)).mul_mul_conjTranspose_same (P + 1)⁻¹
    rw [p.1.eq] at k
    have e : P + P^2 = P * (P + 1) := by noncomm_ring
    rwa [e,mul_assoc,mul_assoc,m,mul_one] at k
  refine ⟨_,l,top_le_one p (a ▸ q),top_le_one q ?_⟩
  rw [a,sub_sub_cancel]
  exact p

/-- **The nearest unitary matrix is at most three times as far from 1 as M.** -/
theorem near_level [Nonempty N] (n : ℕ) (M : Matrix N N ℂ) :
    level n ((near M : Matrix N N ℂ) - 1) ≤ 3 * level n (M - 1) := by
  rcases near_cases M with h | h
  · rw [h,Submonoid.coe_one,sub_self]
    refine (fine_level.mp Fine.zero).trans ?_
    exact mul_nonneg (by norm_num) (level_nonneg n _)
  set W := (near M : Matrix N N ℂ)
  have hW : Wᴴ * W = 1 := star_mul_coe _
  have hW' : W * Wᴴ = 1 := coe_mul_star _
  have pos := best_polar h
  obtain ⟨R,r1,r2,r3⟩ := inverse_bounds pos
  have hM : W * (Wᴴ * M) = M := by rw [← Matrix.mul_assoc,hW',Matrix.one_mul]
  have hs : Mᴴ * W = Wᴴ * M := by
    have e := pos.1.eq
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at e
  set P := Wᴴ * M
  have hP : P * Wᴴ = Mᴴ := by rw [← hs,Matrix.mul_assoc,hW',Matrix.mul_one]
  have sq : P * P = Mᴴ * M := by
    nth_rw 1 [← hs]
    rw [Matrix.mul_assoc,hM]
  have key : P - 1 = R * P * (Wᴴ * (M - 1)) + R * (M - 1)ᴴ := by
    have e : R * ((P + 1) * (P - 1)) = P - 1 := by rw [← Matrix.mul_assoc,r1,Matrix.one_mul]
    rw [← e,Matrix.mul_assoc,← Matrix.mul_assoc P,hP,← Matrix.mul_add,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one]
    congr 1
    have f : (P + 1) * (P - 1) = P * P - 1 := by noncomm_ring
    rw [f,sq]
    noncomm_ring
  have f0 : Fine (MeasureTheory.Measure.dirac ()) n (fun _ : Unit => M - 1) (level n (M - 1)) :=
    fine_level.mpr le_rfl
  have f1 := (f0.left (U := fun _ => Wᴴ) continuous_const fun _ => by
    rw [Matrix.conjTranspose_conjTranspose,hW']).top_left (c := fun _ => R * P) continuous_const
      zero_le_one fun _ => r3
  have f2 := f0.star.top_left (c := fun _ => R) continuous_const zero_le_one fun _ => r2
  have f3 := (f0.sub ((f1.add f2).left (U := fun _ => W) continuous_const fun _ => hW))
  refine fine_level.mp ((f3.mono (le_of_eq (by ring))).of_eq fun _ => ?_)
  rw [← key,Matrix.mul_sub,hM,Matrix.mul_one]
  abel

end
end Theory.WilsonPolarSize
