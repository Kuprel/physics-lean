import math.BosonSource

/-!
# The coherent ground state, its uniqueness and its vacuum overlap
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι]

def vacuum : Fock ι := exponential 0
def coherent (a : ι → ℂ) : Fock ι := W a vacuum

theorem vacuum_norm : ‖vacuum (ι := ι)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),vacuum,gram]
  simp [dot]

theorem coherent_norm (a : ι → ℂ) : ‖coherent a‖ = 1 := by
  rw [coherent,LinearIsometryEquiv.norm_map,vacuum_norm]

theorem overlap (a : ι → ℂ) :
    ⟪vacuum,coherent a⟫_ℂ = (Real.exp (-(‖WithLp.toLp 2 a‖^2)/2):ℂ) := by
  rw [coherent,vacuum,W_exp,inner_smul_right,gram,factor,ofReal_exp,
    EuclideanSpace.norm_sq_eq]
  simp [dot,Complex.conj_mul',ofReal_sum]

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem vacuum_eq : vacuum (ι := ι) = ket 0 1 := by
  apply lp.ext
  funext n
  rw [vacuum,entry,coeff]
  by_cases h : n = 0
  · subst n
    simp [ket,weight,mono]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have e : mono 0 n = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by simpa using hi : n i ≠ 0))
  simp [ket,lp.single_apply,e,h]

theorem coherent_eigen (a : ι → ℂ) (i : ι) :
    Lowers i (coherent a) (a i • coherent a) := by
  have h : Lowers i vacuum (0 : Fock ι) := by
    intro n
    simp [down,vacuum,entry,coeff,mono_inc]
  simpa only [coherent,zero_add,map_smul] using h.displace a

variable {E : ι → ℝ} (he : ∀ i, 0 < E i) (f : ι → ℂ)

omit [DecidableEq ι] in
theorem zero_energy (E : ι → ℝ) : level E 0 = 0 := by simp [level]

theorem ground : (coherent (alpha E f), (↑(-cost E f):ℂ) • coherent (alpha E f)) ∈
    (H he f).graph := by
  rw [coherent,vacuum_eq,← map_smul]
  have h := displaced_ket he f 0 1
  rw [shiftedLevel,zero_energy,zero_sub] at h
  simpa [ket,← lp.single_smul] using h

theorem lower_bound (u : (H he f).domain) :
    -cost E f * ‖u.val‖^2 ≤ (⟪u.val,H he f u⟫_ℂ).re := by
  let D := W (-alpha E f)
  let x := D u.val
  let v : Family x := mode he ((preserves he _).mpr u.property)
  have act : D (H he f u) = (∑ i, (E i:ℂ) • (v i).count) - (cost E f:ℂ) • x := by
    apply lp.ext
    funext n
    rw [FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,free_coord]
    unfold D
    rw [H_coord,shiftedLevel,ofReal_sub,sub_mul]
  have pos : 0 ≤ (⟪∑ i, (E i:ℂ) • (v i).count,x⟫_ℂ).re := by
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [inner_smul_left,conj_ofReal,adjoint (v i).both (v i).low,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (he i).le (by
      change 0 ≤ RCLike.re (K := ℂ) ⟪(v i).lower,(v i).lower⟫_ℂ
      rw [inner_self_eq_norm_sq]; positivity)
  rw [← symmetric he f u u,← D.inner_map_map,act]
  change _ ≤ (⟪_ - (cost E f:ℂ) • x,x⟫_ℂ).re
  rw [inner_sub_left,sub_re,inner_smul_left,conj_ofReal,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    show (⟪x,x⟫_ℂ).re = ‖u.val‖^2 by
      change RCLike.re (K := ℂ) ⟪x,x⟫_ℂ = _
      rw [inner_self_eq_norm_sq,show x = D u.val from rfl,D.norm_map]]
  linarith

omit [DecidableEq ι] in
theorem positive_level (he : ∀ i, 0 < E i) {n : Counts ι} (hn : n ≠ 0) : 0 < level E n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact lt_of_lt_of_le (mul_pos (he i) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)))
    (level_bound he n i)

theorem ground_unique {x : Fock ι} (h : (x,(↑(-cost E f):ℂ) • x) ∈ (H he f).graph) :
    ∃ c : ℂ, x = c • coherent (alpha E f) := by
  let y := W (-alpha E f) x
  refine ⟨y 0,(W (-alpha E f)).injective ?_⟩
  rw [coherent,map_smul,cancel,vacuum_eq]
  apply lp.ext
  funext n
  by_cases hn : n = 0
  · subst n
    simp [ket,y,FunLike.coe_smul]
  have e := (H_graph he f).mp h n
  rw [map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,shiftedLevel,ofReal_sub,ofReal_neg] at e
  have hy : W (-alpha E f) x n = 0 := by
    apply (mul_eq_zero.mp (show (level E n:ℂ) * W (-alpha E f) x n = 0 by
      linear_combination -e)).resolve_left
    exact ofReal_ne_zero.mpr (positive_level he hn).ne'
  simp [hy,ket,lp.single_apply,FunLike.coe_smul,hn]


end
end Theory.FiniteBosons
