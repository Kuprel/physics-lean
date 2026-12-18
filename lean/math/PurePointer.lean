import math.Measurement
import math.QuantumChannels

/-!
# Invariant pointer slots and the unconditioned record

Invariance is quantified over normalized states. A maximally mixed state on
each nonzero slot tests every Kraus operator, including at degenerate slots.
-/

noncomputable section
namespace Theory.Pointer
open Matrix Measurement QuantumChannels
open scoped ComplexOrder

variable {N M I J : Type*} [Fintype N] [DecidableEq N] [Fintype M]
  [Fintype I] [Fintype J] {K : J → Matrix N N ℂ} {P : I → Matrix N N ℂ}

omit [DecidableEq N] in
theorem square_zero {V : J → Matrix M N ℂ}
    (h : ∑ j, (V j)ᴴ * V j = 0) (j : J) : V j = 0 := by
  have ht := congrArg Matrix.trace h
  rw [trace_sum,trace_zero] at ht
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => (posSemidef_conjTranspose_mul_self (V k)).trace_nonneg)).mp ht j
    (Finset.mem_univ _)

omit [DecidableEq N] in
theorem projection_pos {Q : Matrix N N ℂ} (h : Q.IsHermitian) (he : Q * Q = Q) :
    Q.PosSemidef := by
  simpa only [h.eq,he] using posSemidef_conjTranspose_mul_self Q

/-- A left support equation suffices for self-adjoint states. -/
def Stays (K : J → Matrix N N ℂ) (Q : Matrix N N ℂ) : Prop :=
  ∀ ρ : Matrix N N ℂ, ρ.PosSemidef → ρ.trace = 1 → Q * ρ = ρ →
    ∀ n : ℕ, Q * (evolve K)^[n] ρ = (evolve K)^[n] ρ

theorem stays_iff {Q : Matrix N N ℂ} (hh : Q.IsHermitian) (he : Q * Q = Q) :
    Stays K Q ↔ ∀ j, (1 - Q) * K j * Q = 0 := by
  constructor
  · intro h j
    by_cases hz : Q = 0
    · simp [hz]
    have hp := projection_pos hh he
    have ht := Complex.nonneg_iff.mp hp.trace_nonneg
    have hr : Q.trace = (Q.trace.re : ℂ) := Complex.ext rfl ht.2.symm
    have hn : Q.trace.re ≠ 0 := fun e => hz (hp.trace_eq_zero_iff.mp
      (hr.trans (by rw [e,Complex.ofReal_zero])))
    let c := Q.trace.re
    let ρ := c⁻¹ • Q
    have tr : ρ.trace = 1 := by
      rw [show ρ = c⁻¹ • Q from rfl,trace_smul,Complex.real_smul,hr,← Complex.ofReal_mul,
        inv_mul_cancel₀ hn,Complex.ofReal_one]
    have fixed : Q * evolve K Q = evolve K Q := by
      have a : Q * evolve K ρ = evolve K ρ :=
        h ρ (hp.smul (inv_nonneg.mpr ht.1)) tr (by simp [ρ,he]) 1
      have b : Q = c • ρ := (smul_inv_smul₀ hn Q).symm
      have d : evolve K Q = c • evolve K ρ := by
        conv_lhs => rw [b]
        simp only [evolve,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
      rw [d,Matrix.mul_smul,a]
    have kill : (1 - Q) * evolve K Q = 0 := by rw [sub_mul,one_mul,fixed,sub_self]
    let V (j : J) := (1 - Q) * K j * Q
    have gram (i : J) : V i * (V i)ᴴ = (1-Q) * (K i * Q * (K i)ᴴ) * (1-Q) := by
      simp only [V,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hh.eq,
        Matrix.mul_assoc,← Matrix.mul_assoc Q Q,he]
    have sum : ∑ i, ((V i)ᴴ)ᴴ * (V i)ᴴ = 0 := by
      simp only [conjTranspose_conjTranspose,gram,← Matrix.sum_mul,← Matrix.mul_sum]
      change (1 - Q) * evolve K Q * (1 - Q) = 0
      rw [kill,zero_mul]
    exact conjTranspose_eq_zero.mp (square_zero (V := fun i => (V i)ᴴ) sum j)
  · intro h ρ _ _ hρ n
    have step {X : Matrix N N ℂ} (hx : Q * X = X) : Q * evolve K X = evolve K X := by
      rw [evolve,Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have z := h j
      rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at z
      have e := congrArg (fun M => M * X) z
      simp only [Matrix.mul_assoc,hx] at e
      rw [← Matrix.mul_assoc Q,← e]
    induction n with
    | zero => exact hρ
    | succ n ih => rw [Function.iterate_succ_apply']; exact step ih

theorem pointer_slots (h : Projective P) (K : J → Matrix N N ℂ) :
    (∀ i, Stays K (P i)) ↔ ∀ i j, (1 - P i) * K j * P i = 0 :=
  forall_congr' fun i => stays_iff (h.hermitian i) (h.idem i)

theorem commute (h : Projective P) (hs : ∀ i, Stays K (P i)) (i : I) (j : J) :
    P i * K j = K j * P i := by
  classical
  have a (k : I) : K j * P k = P k * K j * P k := by
    have z := (pointer_slots h K).mp hs k j
    rwa [sub_mul,one_mul,sub_mul,sub_eq_zero] at z
  calc
    _ = ∑ k, P i * K j * P k := by rw [← Matrix.mul_sum,h.complete,Matrix.mul_one]
    _ = P i * K j * P i := by
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
      rw [Matrix.mul_assoc,a k,← Matrix.mul_assoc,← Matrix.mul_assoc,
        h.orthogonal i k (Ne.symm hk),zero_mul,zero_mul]
    _ = _ := (a i).symm

theorem weights (h : Projective P) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hs : ∀ i, Stays K (P i)) (ρ : Matrix N N ℂ) (i : I) (n : ℕ) :
    ((evolve K)^[n] ρ * P i).trace = (ρ * P i).trace := by
  have a : pull K (P i) = P i := by
    simp only [pull,Matrix.mul_assoc,commute h hs i]
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul,hk,Matrix.one_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',pairing,a,ih]

theorem no_single_slot (h : Projective P) {ρ : Matrix N N ℂ} {i j : I} (hne : i ≠ j)
    (hi : 0 < (ρ * P i).trace.re) (hj : 0 < (ρ * P j).trace.re) :
    ¬ ∃ k, P k * ρ = ρ := by
  rintro ⟨k,hk⟩
  have only (l : I) (hl : 0 < (ρ * P l).trace.re) : l = k := by
    by_contra hne'
    rw [trace_mul_comm,← hk,← Matrix.mul_assoc,h.orthogonal l k hne',zero_mul,
      trace_zero,Complex.zero_re] at hl
    exact lt_irrefl _ hl
  exact hne ((only i hi).trans (only j hj).symm)

theorem unconditioned (h : Projective P) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hs : ∀ i, Stays K (P i)) {ρ : Matrix N N ℂ} {i j : I} (hne : i ≠ j)
    (hi : 0 < (ρ * P i).trace.re) (hj : 0 < (ρ * P j).trace.re) (n : ℕ) :
    ¬ ∃ k, P k * (evolve K)^[n] ρ = (evolve K)^[n] ρ :=
  no_single_slot h hne (by rw [weights h hk hs]; exact hi) (by rw [weights h hk hs]; exact hj)

end Theory.Pointer
