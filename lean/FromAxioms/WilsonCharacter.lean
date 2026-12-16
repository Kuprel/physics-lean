import FromAxioms.WilsonExpansion

/-!
# Single-plaquette Haar integral

Use the scalar commutant criterion for an irreducible unitary representation.
A nontrivial central phase need not be a sign. In particular the argument
also applies to complex representations.
-/
namespace FromAxioms.Wilson
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
variable {G n : Type*} [TopologicalSpace G] [Group G]
  [Fintype n] [DecidableEq n] [Nonempty n]

structure Colour (G n : Type*) [TopologicalSpace G] [Group G] [Fintype n] [DecidableEq n] where
  ρ : G →* Matrix n n ℂ
  cont : Continuous ρ
  unitary : ∀ g, ρ g⁻¹ = (ρ g)ᴴ
  irreducible : ∀ M, (∀ g, ρ g * M = M * ρ g) → ∃ c : ℂ, M = c • (1 : Matrix n n ℂ)
  z : G
  central : ∀ g, Commute z g
  phase : ℂ
  charged : phase.re ≠ 1
  twist : ∀ g, ρ (z * g) = phase • ρ g

namespace Colour
variable (R : Colour G n)

def χ : C(G,ℝ) :=
  ⟨fun g => (R.ρ g).trace.re / Fintype.card n, by have := R.cont;fun_prop⟩

theorem χ_one : R.χ 1 = 1 := by
  simp [χ,div_self, Fintype.card_ne_zero]

omit [Nonempty n] in
theorem χ_comm (g x : G) : R.χ (g*x) = R.χ (x*g) := by
  simp [χ,trace_mul_comm (R.ρ g)]

omit [Nonempty n] in
theorem χ_inv (g : G) : R.χ g⁻¹ = R.χ g := by
  simp [χ,R.unitary]

omit [Nonempty n] in
theorem pair (g : G) : R.χ (R.z*g) + R.χ (R.z⁻¹*g) = (2*R.phase.re)*R.χ g := by
  rw [← R.χ_inv (R.z⁻¹*g),_root_.mul_inv_rev,inv_inv,R.χ_comm g⁻¹ R.z]
  simp only [χ,ContinuousMap.coe_mk,R.twist,R.unitary,trace_smul,trace_conjTranspose,
    smul_eq_mul,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν]

def kernel (g : G) (i j : n) : ℂ := R.χ g * R.ρ g i j

def mean : Matrix n n ℂ := Matrix.of fun i j => ∫ g, R.kernel g i j ∂ν

omit [Nonempty n] in
theorem kernel_integrable (i j : n) : Integrable (fun g => R.kernel g i j) ν := by
  have := R.cont
  exact (show Continuous fun g => R.kernel g i j by unfold kernel; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Nonempty n] in
theorem right (x : G) (i j : n) :
    (R.mean ν * R.ρ x) i j = ∫ g, (R.χ g:ℂ) * R.ρ (g*x) i j ∂ν := by
  simp only [mean,Matrix.mul_apply,Matrix.of_apply,map_mul,Finset.mul_sum,← mul_assoc]
  erw [integral_finsetSum Finset.univ (fun k _ => (R.kernel_integrable ν i k).mul_const (R.ρ x k j))]
  simp only [integral_mul_const,kernel]

omit [Nonempty n] in
theorem left (x : G) (i j : n) :
    (R.ρ x * R.mean ν) i j = ∫ g, (R.χ g:ℂ) * R.ρ (x*g) i j ∂ν := by
  simp only [mean,Matrix.mul_apply,Matrix.of_apply,map_mul,Finset.mul_sum,
    mul_left_comm (R.χ _:ℂ)]
  erw [integral_finsetSum Finset.univ (fun k _ => (R.kernel_integrable ν k j).const_mul (R.ρ x i k))]
  simp only [integral_const_mul,kernel]

variable [IsTopologicalGroup G] [ν.IsMulLeftInvariant]
  [ν.IsMulRightInvariant] [ν.IsInvInvariant]

omit [Nonempty n] [ν.IsInvInvariant] in
theorem scalar : ∃ c : ℂ, R.mean ν = c • (1 : Matrix n n ℂ) := by
  apply R.irreducible
  intro g
  ext i j
  rw [R.left,R.right]
  let f (x : G) := (R.χ (x*g⁻¹):ℂ) * R.ρ x i j
  have hh := (integral_mul_left_eq_self (μ := ν) f g).trans
    (integral_mul_right_eq_self (μ := ν) f g).symm
  simpa only [f,χ_comm R (g * _) g⁻¹,inv_mul_cancel_left,mul_inv_cancel_right] using hh

theorem real_scalar : ∃ c : ℝ, R.mean ν = (c:ℂ) • (1 : Matrix n n ℂ) := by
  obtain ⟨c,hc⟩ := R.scalar ν
  refine ⟨c.re,?_⟩
  let i : n := Classical.arbitrary n
  have eq : (∫ g, R.kernel g i i ∂ν) = c := by
    simpa [mean] using congrArg (fun M : Matrix n n ℂ => M i i) hc
  have he : conj c = c := by
    rw [← eq,← integral_conj]
    have h := integral_inv_eq_self (fun g => R.kernel g i i) ν
    simpa [kernel,R.unitary,R.χ_inv] using h
  rw [Complex.conj_eq_iff_re.mp he,hc]

omit [Nonempty n] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem trace_mean (x : G) :
    (∫ g, R.χ g * R.χ (g*x) ∂ν) = (R.mean ν * R.ρ x).trace.re / Fintype.card n := by
  let f := fun g => (R.χ g:ℂ) * (R.ρ (g*x)).trace
  have hf : Integrable f ν := by
    have := R.cont
    exact (show Continuous f by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (R.mean ν * R.ρ x).trace = ∫ g, f g ∂ν := by
    simp only [f,Matrix.trace,Matrix.diag_apply,R.right,Finset.mul_sum]
    rw [integral_finsetSum]
    intro i _
    have := R.cont
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  rw [he,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hf, div_eq_mul_inv,
    ← integral_mul_const]
  simp only [f,Complex.reCLM_apply,Complex.re_ofReal_mul,χ,ContinuousMap.coe_mk,
    div_eq_mul_inv,mul_assoc]

def coeff := ∫ g, R.χ g * R.χ g ∂ν

theorem convolution (x : G) :
    (∫ g, R.χ g * R.χ (g*x) ∂ν) = R.coeff ν * R.χ x := by
  obtain ⟨c,hc⟩ := R.real_scalar ν
  have aux (y : G) : (∫ g, R.χ g * R.χ (g*y) ∂ν) = c * R.χ y := by
    rw [R.trace_mean,hc,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact mul_div_assoc ..
  have he : R.coeff ν = c := by simpa [R.χ_one,coeff] using aux 1
  rw [he,aux]

omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] [IsTopologicalGroup G] in
theorem positive [ν.IsOpenPosMeasure] : 0 < R.coeff ν :=
  (R.χ.continuous.mul R.χ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => mul_self_nonneg _) (x := 1) (by simp [R.χ_one])


end Colour
end
end FromAxioms.Wilson
