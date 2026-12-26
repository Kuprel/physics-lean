import math.WilsonPair
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Variance of a character

Let ρ be a unitary representation of a compact group on N dimensions which is not
trivial. Under Haar measure the real part of its trace has variance at least 1/2, so the
normalized trace has variance at least 1/(2N²). No irreducibility is needed.

Proof. Averages of multiplicative families of matrices are orthogonal projections
(`Family.idem`, `Family.herm`). Let Q be the average of ρ and put ρ' = ρ - Q. The mean of
|tr ρ'|² is the trace of the average of ρ' ⊗ conj ρ'. That projection fixes the nonzero
vector 1 - Q, so its trace is at least one. The mean of (tr ρ')² is the trace of the
average of ρ' ⊗ ρ', which is not negative.
-/

set_option autoImplicit false

namespace Theory.WilsonPair
open Filter MeasureTheory Matrix Theory.WilsonTransfer
open scoped ComplexConjugate Kronecker
noncomputable section

/-! ## Averages of multiplicative families -/

section
variable {G : Type} [Group G] [TopologicalSpace G] {n : Type} [Fintype n]

/-- A continuous family of matrices with σ(g)σ(h) = σ(gh) and σ(g)* = σ(g⁻¹). The matrix
σ(1) is a projection and need not be the unit matrix. -/
structure Family (σ : G → Matrix n n ℂ) : Prop where
  cont : Continuous σ
  mul : ∀ g h, σ g * σ h = σ (g*h)
  star : ∀ g, (σ g)ᴴ = σ g⁻¹

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]

/-- Haar average of a matrix-valued function. -/
def average (σ : G → Matrix n n ℂ) : Matrix n n ℂ := fun i j => ∫ g, σ g i j ∂ν

omit [Group G] [IsTopologicalGroup G] [Fintype n] in
theorem entry_int {σ : G → Matrix n n ℂ} (h : Continuous σ) (i j : n) :
    Integrable (fun g => σ g i j) ν :=
  (h.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] in
theorem trace_average {σ : G → Matrix n n ℂ} (h : Continuous σ) :
    (average ν σ).trace = ∫ g, (σ g).trace ∂ν :=
  (integral_finsetSum _ fun i _ => entry_int ν h i i).symm

variable [ν.IsHaarMeasure] {σ : G → Matrix n n ℂ}

theorem Family.absorb (h : Family σ) (g : G) : σ g * average ν σ = average ν σ := by
  ext i j
  have e : ∫ x, σ (g*x) i j ∂ν = ∫ x, σ x i j ∂ν := integral_mul_left_eq_self (fun x => σ x i j) g
  simp only [← h.mul,Matrix.mul_apply] at e
  rw [integral_finsetSum _ fun k _ => (entry_int ν h.cont k j).const_mul _] at e
  simpa only [Matrix.mul_apply,average,integral_const_mul] using e

theorem Family.idem (h : Family σ) : average ν σ * average ν σ = average ν σ := by
  ext i j
  have a (g : G) : ∑ k, σ g i k * average ν σ k j = average ν σ i j := by
    rw [← Matrix.mul_apply,h.absorb ν]
  have e : ∫ g, ∑ k, σ g i k * average ν σ k j ∂ν = average ν σ i j := by
    simp only [a,integral_const,probReal_univ,one_smul]
  rw [integral_finsetSum _ fun k _ => (entry_int ν h.cont i k).mul_const _] at e
  simpa only [Matrix.mul_apply,average,integral_mul_const] using e

theorem Family.herm (h : Family σ) : (average ν σ)ᴴ = average ν σ := by
  have a (g : G) : (average ν σ)ᴴ * σ g = (average ν σ)ᴴ := by
    have e := congrArg conjTranspose (h.absorb ν g⁻¹)
    rwa [conjTranspose_mul,h.star,inv_inv] at e
  have b : (average ν σ)ᴴ * average ν σ = (average ν σ)ᴴ := by
    ext i j
    have a (g : G) : ∑ k, (average ν σ)ᴴ i k * σ g k j = (average ν σ)ᴴ i j := by
      rw [← Matrix.mul_apply,a]
    have e : ∫ g, ∑ k, (average ν σ)ᴴ i k * σ g k j ∂ν = (average ν σ)ᴴ i j := by
      simp only [a,integral_const,probReal_univ,one_smul]
    rw [integral_finsetSum _ fun k _ => (entry_int ν h.cont k j).const_mul _] at e
    simpa only [Matrix.mul_apply,average,integral_const_mul] using e
  have c := congrArg conjTranspose b
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at c
  exact b.symm.trans c

theorem Family.absorb_right (h : Family σ) (g : G) : average ν σ * σ g = average ν σ := by
  have e := congrArg conjTranspose (h.absorb ν g⁻¹)
  rwa [conjTranspose_mul,h.star,inv_inv,h.herm ν] at e

/-- The trace of the average is the sum of the squared entries. -/
theorem Family.trace (h : Family σ) :
    (average ν σ).trace = ((∑ i, ∑ j, ‖average ν σ i j‖^2 : ℝ) : ℂ) := by
  have e : (average ν σ).trace = (average ν σ * (average ν σ)ᴴ).trace := by rw [h.herm ν,h.idem ν]
  rw [e]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

omit [IsTopologicalGroup G] [ν.IsHaarMeasure] in
/-- A nonzero vector fixed by the family makes that trace at least one. -/
theorem Family.trace_ge (h : Family σ) {v : n → ℂ} (hv : v ≠ 0) (fix : ∀ g, σ g *ᵥ v = v) :
    1 ≤ ∑ i, ∑ j, ‖average ν σ i j‖^2 := by
  have m : average ν σ *ᵥ v = v := by
    ext i
    have e : ∫ g, (σ g *ᵥ v) i ∂ν = v i := by simp [fix]
    simp only [mulVec,dotProduct] at e ⊢
    rw [integral_finsetSum _ fun k _ => (entry_int ν h.cont i k).mul_const _] at e
    simpa only [average,integral_mul_const] using e
  have p : 0 < ∑ j, ‖v j‖^2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hj) 2⟩
  have c : ∑ i, ‖v i‖^2 ≤ (∑ i, ∑ j, ‖average ν σ i j‖^2) * ∑ j, ‖v j‖^2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have a : ‖v i‖ ≤ ∑ j, ‖average ν σ i j‖ * ‖v j‖ := by
      conv_lhs => rw [← m]
      simp only [mulVec,dotProduct]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  exact le_of_mul_le_mul_right (by rwa [one_mul]) p

end

/-! ## The variance -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem family : Family R.ρ := ⟨R.cont,fun _ _ => (map_mul _ _ _).symm,fun g => (R.unitary g).symm⟩

/-- The representation with its invariant vectors removed. -/
def moving (g : G) : Matrix N N ℂ := R.ρ g - average ν R.ρ

theorem moving_family : Family (moving R ν) := by
  have h := family R
  refine ⟨R.cont.sub continuous_const,fun x y => ?_,fun x => ?_⟩
  · simp only [moving]
    rw [sub_mul,mul_sub,mul_sub,h.absorb ν,h.absorb_right ν,h.idem ν,h.mul]
    abel
  rw [moving,conjTranspose_sub,h.star,h.herm ν]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem conj_family {n : Type} [Fintype n] {σ : G → Matrix n n ℂ} (h : Family σ) :
    Family fun g => σ g ⊗ₖ (σ g).map conj := by
  refine ⟨?_,fun x y => ?_,fun x => ?_⟩
  · refine continuous_matrix fun i j => ?_
    exact (h.cont.matrix_elem _ _).mul (Complex.continuous_conj.comp (h.cont.matrix_elem _ _))
  · rw [← mul_kronecker_mul,h.mul,← Matrix.map_mul,h.mul]
  rw [conjTranspose_kronecker,h.star]
  congr 1
  ext i j
  have e := congrFun (congrFun (h.star x) i) j
  rw [conjTranspose_apply] at e
  simp only [conjTranspose_apply,map_apply,← e]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem double_family {n : Type} [Fintype n] {σ : G → Matrix n n ℂ} (h : Family σ) :
    Family fun g => σ g ⊗ₖ σ g := by
  refine ⟨?_,fun x y => ?_,fun x => ?_⟩
  · refine continuous_matrix fun i j => ?_
    exact (h.cont.matrix_elem _ _).mul (h.cont.matrix_elem _ _)
  · rw [← mul_kronecker_mul,h.mul]
  rw [conjTranspose_kronecker,h.star]

/-- **Variance of a character.** For a representation which is not trivial the normalized
real trace has Haar variance at least 1/(2N²), where N is the dimension. -/
theorem variance_ge [Nonempty N] (hr : ∃ g, R.ρ g ≠ 1) :
    1 / (2 * (Fintype.card N : ℝ)^2) ≤ variance R ν := by
  let σ := moving R ν
  have h : Family σ := moving_family R ν
  let F (g : G) := (σ g).trace
  have cF : Continuous F := h.cont.matrix_trace
  -- the vector fixed by the doubled family
  let v : N × N → ℂ := fun p => σ 1 p.1 p.2
  have hv : v ≠ 0 := by
    intro z
    obtain ⟨g,hg⟩ := hr
    apply hg
    have q : average ν R.ρ = 1 := by
      have e : σ 1 = 0 := Matrix.ext fun i j => congrFun z (i,j)
      change R.ρ 1 - average ν R.ρ = 0 at e
      rw [map_one] at e
      exact (sub_eq_zero.mp e).symm
    have e := (family R).absorb ν g
    rwa [q,mul_one] at e
  have fix (g : G) : (σ g ⊗ₖ (σ g).map conj) *ᵥ v = v := by
    have e : σ g * σ 1 * (σ g)ᴴ = σ 1 := by rw [h.star,h.mul,h.mul,mul_one,mul_inv_cancel]
    ext ⟨i,j⟩
    have k := congrFun (congrFun e i) j
    rw [Matrix.mul_apply] at k
    simp only [Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply,Complex.star_def] at k
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,map_apply,v]
    rw [← k,Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have a : ∫ g, F g * conj (F g) ∂ν =
      ((∑ i, ∑ j, ‖average ν (fun g => σ g ⊗ₖ (σ g).map conj) i j‖^2 : ℝ) : ℂ) := by
    rw [← (conj_family h).trace ν,trace_average ν (conj_family h).cont]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [trace_kronecker,F]
    congr 1
    simp [Matrix.trace]
  have b : ∫ g, F g * F g ∂ν =
      ((∑ i, ∑ j, ‖average ν (fun g => σ g ⊗ₖ σ g) i j‖^2 : ℝ) : ℂ) := by
    rw [← (double_family h).trace ν,trace_average ν (double_family h).cont]
    exact integral_congr_ae (Eventually.of_forall fun g => (trace_kronecker _ _).symm)
  have a1 := (conj_family h).trace_ge ν hv fix
  have b0 : 0 ≤ ∑ i, ∑ j, ‖average ν (fun g => σ g ⊗ₖ σ g) i j‖^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ci {f : G → ℂ} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have s : 1 ≤ 2 * ∫ g, (F g).re^2 ∂ν := by
    have c1 := ci (cF.mul (Complex.continuous_conj.comp cF))
    have c2 := ci (cF.mul cF)
    have e : ∫ g, (F g * conj (F g) + F g * F g).re ∂ν = 2 * ∫ g, (F g).re^2 ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    have r := integral_re (𝕜 := ℂ) (c1.add c2)
    simp only [Pi.add_apply] at r
    rw [integral_add c1 c2] at r
    have a : ∫ g, (F * (conj ∘ F)) g ∂ν = _ := a
    have b : ∫ g, (F * F) g ∂ν = _ := b
    rw [a,b] at r
    change ∫ g, (F g * conj (F g) + F g * F g).re ∂ν = _ at r
    have z (x : ℝ) : RCLike.re (x : ℂ) = x := Complex.ofReal_re x
    rw [← e,r,← Complex.ofReal_add,z]
    linarith only [a1,b0]
  have t (g : G) : R.trace g - centre R ν = (F g).re / Fintype.card N := by
    have m : centre R ν = (average ν R.ρ).trace.re / Fintype.card N := by
      rw [trace_average ν R.cont]
      have k := integral_re (𝕜 := ℂ) (ci R.cont.matrix_trace)
      change ∫ g, (R.ρ g).trace.re ∂ν = (∫ g, (R.ρ g).trace ∂ν).re at k
      rw [← k,← integral_div]
      rfl
    rw [m,Colour.trace,← sub_div]
    simp only [F,σ,moving,trace_sub,Complex.sub_re]
  have n0 : (0:ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  unfold variance
  simp only [t,div_pow]
  rw [integral_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have n2 : (0:ℝ) < (Fintype.card N : ℝ)^2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right s n2.le]

end
end
end Theory.WilsonPair
