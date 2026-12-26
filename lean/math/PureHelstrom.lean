import math.PureSpectralTests

/-!
# Minimum error in binary quantum discrimination

The decision variable E ranges over all effects. The positive spectral
projection of the prior-weighted difference is an optimal effect. Orthogonal
supports are expressed by the vanishing matrix product of the two densities.
-/

noncomputable section
namespace Theory.Helstrom
open Matrix TraceDistance SpectralTests Capacity
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A ρ σ E : Matrix n n ℂ} {p q : ℝ}

/-- Trace norm on Hermitian matrices. -/
def traceNorm (h : A.IsHermitian) := ∑ i, |h.eigenvalues i|

def Effect (E : Matrix n n ℂ) := E.PosSemidef ∧ (1-E).PosSemidef

/-- Choose the first state on outcome E, the second on the complement. -/
def error (p q : ℝ) (ρ σ E : Matrix n n ℂ) :=
  p * (ρ * (1-E)).trace.re + q * (σ * E).trace.re

theorem test_ceiling (h : A.IsHermitian) (he : Effect E) :
    2 * (A * E).trace.re ≤ A.trace.re + traceNorm h := by
  have hsum : (A * E).trace.re =
      ∑ i, h.eigenvalues i * readIn h.eigenvectorUnitary E i := by
    have hx := spec_expectation h (fun x => x) E
    rwa [spec_id] at hx
  have ht : A.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues,Complex.re_sum]
    rfl
  rw [hsum,ht,traceNorm,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let U := h.eigenvectorUnitary
  have lo := read_nonneg he.1 U i
  have hi := read_nonneg he.2 U i
  have hid : readIn U 1 i = 1 := by
    rw [readIn,Matrix.mul_one,Unitary.coe_star_mul_self,one_apply_eq,Complex.one_re]
  rw [read_sub,hid,sub_nonneg] at hi
  rcases le_total 0 (h.eigenvalues i) with ha | ha
  · rw [abs_of_nonneg ha]
    linarith only [mul_le_of_le_one_right ha hi]
  · rw [abs_of_nonpos ha]
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha lo]

theorem test_reaches (h : A.IsHermitian) :
    2 * (A * positiveTest h).trace.re = A.trace.re + traceNorm h := by
  have e : A * positiveTest h = spec h (fun x => x * mask x) := by
    have a := spec_mul h (fun x => x) mask
    rwa [spec_id] at a
  have ht : A.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues,Complex.re_sum]
    rfl
  rw [e,spec_trace,ht,traceNorm,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mask
  split
  · rename_i hpos; rw [abs_of_pos hpos]; ring
  · rename_i hneg; rw [abs_of_nonpos (le_of_not_gt hneg)]; ring

theorem bookkeeping (ha : ρ.trace = 1) (hb : σ.trace = 1) (hs : p+q = 1)
    (E : Matrix n n ℂ) :
    2 * error p q ρ σ E =
      1 + (p • ρ - q • σ).trace.re - 2 * ((p • ρ - q • σ) * E).trace.re := by
  simp only [error,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,ha,hb,Complex.one_re]
  linarith only [hs]

theorem minimum_error (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    let h := (hρ.smul hp.le).isHermitian.sub (hσ.smul hq.le).isHermitian
    Effect (positiveTest h) ∧ positiveTest h * positiveTest h = positiveTest h ∧
    error p q ρ σ (positiveTest h) = (1 - traceNorm h) / 2 ∧
    ∀ E, Effect E → (1 - traceNorm h) / 2 ≤ error p q ρ σ E := by
  intro h
  obtain ⟨t,u,v⟩ := is_test h
  refine ⟨⟨t,u⟩,v,?_,?_⟩
  · linarith only [bookkeeping ha hb hs (positiveTest h),test_reaches h]
  · intro E he
    linarith only [bookkeeping ha hb hs E,test_ceiling h he]

theorem zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hp : 0 < p) (hq : 0 < q) :
    (∃ E, Effect E ∧ error p q ρ σ E = 0) ↔ ρ * σ = 0 := by
  constructor
  · rintro ⟨E,he,hz⟩
    have a := trace_mul_posSemidef_nonneg _ _ hρ he.2
    have b := trace_mul_posSemidef_nonneg _ _ hσ he.1
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg_left (mul_nonneg hp.le a.1)
      (mul_nonneg hq.le b.1)).mp hz
    have e₁ : (ρ * (1-E)).trace = 0 :=
      Complex.ext ((mul_eq_zero.mp h₁).resolve_left hp.ne') a.2
    have e₂ : (σ * E).trace = 0 :=
      Complex.ext ((mul_eq_zero.mp h₂).resolve_left hq.ne') b.2
    have f := mul_eq_zero_of_trace_mul_eq_zero _ _ he.2 hρ
      ((trace_mul_comm _ _).trans e₁)
    have g := mul_eq_zero_of_trace_mul_eq_zero _ _ hσ he.1 e₂
    rw [mul_sub,Matrix.mul_one,sub_eq_zero] at f
    rw [f,Matrix.mul_assoc,g,Matrix.mul_zero]
  · intro h
    let E := positiveTest hρ.isHermitian
    refine ⟨E,⟨(is_test _).1,(is_test _).2.1⟩,?_⟩
    have a : (1-E) * ρ = 0 := by rw [sub_mul,one_mul,support_mul hρ,sub_self]
    have b : E * σ = 0 := by
      rw [show E = _ from (support_factor hρ).symm,Matrix.mul_assoc,h,mul_zero]
    rw [error,trace_mul_comm ρ,trace_mul_comm σ,a,b]; simp

theorem formula_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    let h := (hρ.smul hp.le).isHermitian.sub (hσ.smul hq.le).isHermitian
    (1 - traceNorm h) / 2 = 0 ↔ ρ * σ = 0 := by
  intro h
  obtain ⟨he,_,ht,hmin⟩ := minimum_error hρ hσ ha hb hp hq hs
  rw [← zero_iff hρ hσ hp hq]
  constructor
  · exact fun hx => ⟨_,he,ht.trans hx⟩
  · rintro ⟨E,hE,hz⟩
    refine le_antisymm ((hmin E hE).trans_eq hz) ?_
    rw [← ht,error]
    exact add_nonneg (mul_nonneg hp.le (trace_mul_posSemidef_nonneg _ _ hρ he.2).1)
      (mul_nonneg hq.le (trace_mul_posSemidef_nonneg _ _ hσ he.1).1)

end Theory.Helstrom
