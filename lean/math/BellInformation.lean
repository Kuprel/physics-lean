import math.CHSHMoments
import math.QuantumIsolation
import math.EntropyRigidity
import math.Dephasing
import math.NoisyBell

/-!
# What a Bell violation costs in correlations and free energy

The same estimate applies to unsharp local measurements. The thermal
comparison is in a product energy basis, but the levels may be degenerate
and the energies need not be additive. The observed state is arbitrary.
-/
namespace Theory.BellInformation
open Matrix Real Locc TraceDistance ConditionalInformation Shannon Composite
open scoped Kronecker ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Any bound on normalized states controls the response to perturbations
in trace distance. The score need not be a positive operator. -/
theorem response {ρ σ X : M} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hq : σ.PosSemidef) (hs : σ.trace = 1) {b : ℝ}
    (bound : ∀ τ : M, τ.PosSemidef → τ.trace = 1 → |(τ*X).trace.re| ≤ b) :
    |(ρ*X).trace.re - (σ*X).trace.re| ≤ 2*b*distance hp hq := by
  let d := distance hp hq
  have scale (Z : M) (hz : Z.PosSemidef) (tr : Z.trace = (d:ℂ)) :
      |(Z*X).trace.re| ≤ b * d := by
    rcases (show 0 ≤ d from (distance_mem hp hq ht hs).1).eq_or_lt with hd|hd
    · rw [← hd,Complex.ofReal_zero] at tr
      rw [zero_of_trace hz tr,zero_mul,trace_zero,Complex.zero_re,abs_zero,← hd,mul_zero]
    have one : (d⁻¹ • Z).trace = 1 := by
      rw [trace_smul,tr,Complex.real_smul,Complex.ofReal_inv,
        inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
    have h := bound _ (hz.smul (inv_nonneg.mpr hd.le)) one
    rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd] at h
    exact h.trans_eq (mul_comm d b)
  obtain ⟨P,N,hP,hN,eq,tP,tN⟩ := jordan hp hq ht hs
  rw [← Complex.sub_re,← trace_sub,← Matrix.sub_mul,eq,Matrix.sub_mul,trace_sub,
    Complex.sub_re,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (scale P hP tP) (scale N hN tN))

/-- Both effects (1 ± X)/2 are positive. -/
def Binary (X : M) := (1+X).PosSemidef ∧ (1-X).PosSemidef

/-- This covers all Hermitian contractions, in particular every
traditional ±1-valued projective observable. -/
theorem binary_iff {X : M} :
    Binary X ↔ X.IsHermitian ∧ (1-X*X).PosSemidef := by
  refine ⟨fun h => ⟨CHSHMoments.hermitian_of_lower h.1,
    CHSHMoments.square_le_one h.1 h.2⟩,?_⟩
  rintro ⟨h,e⟩
  have half (U : M) (eq : Uᴴ * U + (1-X*X) = U + U) : U.PosSemidef := by
    have pos := ((posSemidef_conjTranspose_mul_self U).add e).smul
      (show (0:ℝ) ≤ 1/2 by norm_num)
    rwa [eq,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at pos
  exact ⟨half _ (by rw [conjTranspose_add,conjTranspose_one,h.eq]; noncomm_ring),
    half _ (by rw [conjTranspose_sub,conjTranspose_one,h.eq]; noncomm_ring)⟩

theorem Binary.of_sharp {X : M} (h : X.IsHermitian) (e : X*X = 1) : Binary X :=
  binary_iff.mpr ⟨h,by rw [e,sub_self]; exact PosSemidef.zero⟩

theorem expectation {ρ X : M} (hp : ρ.PosSemidef) (h : Binary X) :
    |(ρ*X).trace.re| ≤ ρ.trace.re ∧ (ρ*X).trace.im = 0 := by
  have a := Capacity.trace_mul_posSemidef_nonneg _ _ hp h.1
  have b := Capacity.trace_mul_posSemidef_nonneg _ _ hp h.2
  rw [Matrix.mul_add,Matrix.mul_one,trace_add,Complex.add_re,Complex.add_im] at a
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,Complex.sub_im] at b
  exact ⟨abs_le.mpr ⟨by linarith [a.1],by linarith [b.1]⟩,by linarith [a.2,b.2]⟩

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
local notation "L" => Matrix m m ℂ
local notation "R" => Matrix n n ℂ
local notation "P" => Matrix (m × n) (m × n) ℂ

def settings (A B : L) (C D : R) := A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D

/-- Amount by which the score exceeds the classical bound. -/
def excess (ρ X : P) := max 0 (|(ρ * X).trace.re| - 2)

variable {A B : Matrix m m ℂ} {C D : Matrix n n ℂ} (ha : Binary A) (hb : Binary B)
  (hc : Binary C) (hd : Binary D)

include ha hb hc hd

theorem product {α : L} {β : R} (hα : α.PosSemidef) (hβ : β.PosSemidef) :
    |((α ⊗ₖ β) * (settings A B C D)).trace.re| ≤ 2 * α.trace.re * β.trace.re := by
  obtain ⟨a,ai⟩ := expectation hα ha
  obtain ⟨b,bi⟩ := expectation hα hb
  obtain ⟨c,-⟩ := expectation hβ hc
  obtain ⟨d,-⟩ := expectation hβ hd
  simp only [settings,Matrix.mul_sub,Matrix.mul_add,trace_add,trace_sub,
    Capacity.trace_kronecker_mul,Complex.sub_re,Complex.add_re,Complex.mul_re,ai,bi,zero_mul,
    sub_zero]
  exact chsh_real_scaled _ _ _ _ _ _ a b c d

theorem classical {σ : P} (sep : Separable σ) (tr : σ.trace = 1) :
    |(σ * (settings A B C D)).trace.re| ≤ 2 := by
  obtain ⟨I,_,α,β,hα,hβ,rfl⟩ := sep
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i, |((α i ⊗ₖ β i) * settings A B C D).trace.re| ≤
        ∑ i : I, (2:ℝ) * (α i ⊗ₖ β i).trace.re := by
      refine Finset.sum_le_sum fun i _ => ?_
      have him := (Complex.nonneg_iff.mp (hα i).trace_nonneg).2.symm
      rw [trace_kronecker,Complex.mul_re,him,zero_mul,sub_zero,← mul_assoc]
      exact product ha hb hc hd (hα i) (hβ i)
    _ = 2 := by rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,tr,Complex.one_re,mul_one]

theorem quantum {ρ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    |(ρ*(settings A B C D)).trace.re| ≤ 2*√2 ∧ (ρ*(settings A B C D)).trace.im = 0 :=
  CHSHMoments.unsharp hp ht A B C D ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd.1 hd.2

/-- Every separable comparison has a measurable trace-distance gap. -/
theorem witness {ρ σ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hq : σ.PosSemidef) (hs : σ.trace = 1) (sep : Separable σ) :
    excess ρ (settings A B C D) ^ 2 ≤ 32 * distance hp hq ^ 2 := by
  have h := response (X := (settings A B C D)) (b := 2*√2) hp ht hq hs
    (fun _ h t => (quantum ha hb hc hd h t).1)
  have r := (abs_sub_abs_le_abs_sub (ρ*(settings A B C D)).trace.re (σ*(settings A B C D)).trace.re).trans h
  have h0 := (distance_mem hp hq ht hs).1
  have le : excess ρ (settings A B C D) ≤ 2*(2*√2)*distance hp hq :=
    max_le (by positivity) (by linarith only [r,classical ha hb hc hd sep hs])
  have sq := pow_le_pow_left₀ (show 0 ≤ excess ρ (settings A B C D) from le_max_left _ _) le 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at sq
  linarith only [sq]

/-- Every separable reference pays this relative-entropy cost, including
singular references without the required support. -/
theorem divergence {ρ σ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hq : σ.PosSemidef) (hs : σ.trace = 1) (sep : Separable σ) :
    ↑(excess ρ (settings A B C D) ^ 2 / 16 : ℝ) ≤ RelativeEntropy.relativeEntropy ρ σ := by
  refine le_trans ?_ (QuantumPinsker.pinsker hp hq ht hs)
  rw [EReal.coe_le_coe_iff]
  linarith only [witness ha hb hc hd hp ht hq hs sep]

theorem information {ρ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    excess ρ (settings A B C D) ^ 2 ≤ 16 * mutualInformation 1 ρ := by
  have sep := separable_product (ptraceB_posSemidef hp) (ptraceA_posSemidef hp)
  have w := divergence ha hb hc hd hp ht (QuantumIsolation.separate_pos hp)
    (QuantumIsolation.separate_trace ht) sep
  have h := EReal.coe_le_coe_iff.mp (w.trans_eq (MutualDivergence.identity hp))
  linarith only [h]

omit ha hb hc hd

private theorem single_pos {J : Type*} [DecidableEq J] [Fintype J] (i : J) :
    (single i i (1:ℂ)).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self (single i i (1:ℂ))

/-- Product-basis diagonal states are separable even if their diagonal
probabilities are strongly correlated. -/
theorem diagonal_separable (p : m × n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Separable (diagonal (fun i => (p i : ℂ))) := by
  let Q (i : m × n) := (p i : ℂ) • (single i.1 i.1 (1:ℂ) ⊗ₖ single i.2 i.2 (1:ℂ))
  have eq : diagonal (fun i => (p i : ℂ)) = ∑ i, Q i := by
    ext j k
    simp only [Q,single_kronecker_single,mul_one,Prod.mk.eta,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [single_apply,diagonal_apply]
    · intro i _ ne
      simp [ne]
    · simp
  rw [eq]
  exact Separable.sum _ _ fun i _ =>
    (separable_product (single_pos _) (single_pos _)).smul (hp i)

include ha hb hc hd

/-- Measuring in the product basis must erase at least this much coherence.
No temperature or equilibrium model enters this bound. -/
theorem coherence {ρ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    excess ρ (settings A B C D) ^ 2 ≤
      16 * (shannon 1 (Dephasing.populations ρ) - vonNeumann 1 ρ) := by
  have w := divergence ha hb hc hd hp ht (Dephasing.positive hp)
    (Dephasing.normalized ht) (diagonal_separable _ (Dephasing.nonneg hp))
  have h := EReal.coe_le_coe_iff.mp (w.trans_eq (Dephasing.identity hp))
  linarith only [h]

open Thermal
/-- The energy populations and Bell excess consume separate parts of
the same free-energy gap, even for degenerate nonadditive energies. -/
theorem free_energy [Nonempty (m × n)] {ρ : P} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (E : m × n → ℝ) {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    let p := Dephasing.populations ρ
    let q := gibbs E k T
    k*T * (excess ρ (settings A B C D) ^ 2 + 32 * ClassicalContinuity.variation p q ^ 2) ≤
      16 * (meanEnergy E p - meanEnergy E q -
        T * (vonNeumann k ρ - vonNeumann k (density E k T))) := by
  dsimp only
  rw [Dephasing.free_energy E hk hT ht]
  have v := FinitePinsker.pinsker (Dephasing.nonneg hp) (fun i => (gibbs_pos E k T i).le)
    (Dephasing.total ht) (gibbs_sum E k T) (fun i _ => gibbs_pos E k T i)
  have pos := (mul_pos hk hT).le
  linarith only [mul_le_mul_of_nonneg_left (coherence ha hb hc hd hp ht) pos,
    mul_le_mul_of_nonneg_left v pos]

omit ha hb hc hd

private theorem tilt_binary {c s : ℝ} (h : c^2+s^2 = 1) : Binary (tilt c s) :=
  Binary.of_sharp (tilt_conjTranspose c s) (tilt_sq h)

/-- The observed visibility alone certifies a minimum correlation and
a minimum entropy increase in a product-basis readout. -/
theorem noisy_cost {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (max 0 (2*√2*v-2))^2 ≤ 16 * min (mutualInformation 1 (NoisyBell.state v))
      (shannon 1 (Dephasing.populations (NoisyBell.state v)) - vonNeumann 1 (NoisyBell.state v)) := by
  obtain ⟨hp,ht⟩ := NoisyBell.density v hv hv'
  have a := tilt_binary (c := 1) (s := 0) (by norm_num)
  have b := tilt_binary (c := 0) (s := 1) (by norm_num)
  have e : (√2/2)^2 + (√2/2)^2 = 1 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have c := tilt_binary e
  have d := tilt_binary (c := √2/2) (s := -(√2/2)) (by rw [neg_sq]; exact e)
  rw [← NoisyBell.magnitude v hv, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  exact le_min (information a b c d hp ht) (coherence a b c d hp ht)

end
end Theory.BellInformation
