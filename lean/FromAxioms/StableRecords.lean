import FromAxioms.Measurement

/-!
# When do measurement records persist?

A pointer slot is stable under arbitrarily many applications of a channel
iff every Kraus operator has zero leakage from that slot. Testing just
the normalized projector for one step suffices, including the degenerate
case of zero-dimensional slots (where the test is vacuous).

Before conditioning, two positive Born weights exclude support in any
single pointer slot, regardless of subsequent stability.
-/
namespace FromAxioms.StableRecords
open Matrix Measurement Composite
open scoped ComplexOrder
noncomputable section

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]

abbrev Mat (N : Type*) := Matrix N N ℂ

def step (K : J → Mat N) (ρ : Mat N) := ∑ j, K j * ρ * (K j)ᴴ

def Stable (P : I → Mat N) (K : J → Mat N) :=
  ∀ i ρ, ρ.PosSemidef → ρ.trace = 1 → P i * ρ = ρ → ∀ n : ℕ,
    let σ := (step K)^[n] ρ
    σ.PosSemidef ∧ σ.trace = 1 ∧ P i * σ = σ

omit [DecidableEq N] in
theorem trace_step (K : J → Mat N) (ρ : Mat N) :
    (step K ρ).trace = ((∑ j, (K j)ᴴ * K j) * ρ).trace := by
  simp only [step,Matrix.sum_mul,trace_sum,trace_mul_cycle (K _) ρ]

omit [DecidableEq N] in
private theorem step_smul (K : J → Mat N) (ρ : Mat N) (z : ℂ) :
    step K (z • ρ) = z • step K ρ := by
  simp only [step,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

private theorem leakage (P : Mat N) (hh : P.IsHermitian) (hp : P * P = P)
    (K : J → Mat N) (ht : P * step K P = step K P) (j : J) :
    (1-P) * K j * P = 0 := by
  let B := fun l => (1-P) * K l * P
  have he : ∑ l, B l * (B l)ᴴ = (1-P) * step K P * (1-P)ᴴ := by
    rw [step,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [B]
    rw [conjTranspose_mul,conjTranspose_mul,hh.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ((1-P) * K l) P P,hp]
  rw [Matrix.sub_mul,one_mul,ht,sub_self,zero_mul] at he
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  have hs := congrArg Matrix.trace he
  rw [trace_sum,trace_zero] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => (posSemidef_self_mul_conjTranspose (B l)).trace_nonneg)).mp hs j
      (Finset.mem_univ j)

theorem stable_iff (P : I → Mat N) (hP : Projective P)
    (K : J → Mat N) (hK : ∑ j, (K j)ᴴ * K j = 1) :
    Stable P K ↔ ∀ i j, (1-P i) * K j * P i = 0 := by
  constructor
  · intro h i j
    by_cases hz : P i = 0
    · rw [hz,mul_zero]
    have pos : (P i).PosSemidef := by
      simpa only [(hP.hermitian i).eq,hP.idem] using posSemidef_self_mul_conjTranspose (P i)
    have hn : (P i).trace ≠ 0 := mt pos.trace_eq_zero_iff.mp hz
    have hh := (h i ((P i).trace⁻¹ • P i) (pos.smul (inv_nonneg.mpr pos.trace_nonneg))
      (by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ hn])
      (by rw [Matrix.mul_smul,hP.idem]) 1).2.2
    rw [Function.iterate_one,step_smul,Matrix.mul_smul] at hh
    apply leakage _ (hP.hermitian i) (hP.idem i) K _ j
    exact smul_right_injective _ (inv_ne_zero hn) hh
  · intro h i ρ hρ ht hs n
    induction n with
    | zero => exact ⟨hρ,ht,hs⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hp,ht',hs'⟩ := ih
      refine ⟨posSemidef_sum _ (fun j _ => hp.mul_mul_conjTranspose_same (K j)),
        by rw [trace_step,hK,one_mul,ht'],?_⟩
      have aux {σ : Mat N} (he : P i * σ = σ) : P i * step K σ = step K σ := by
        apply Eq.symm
        apply sub_eq_zero.mp
        rw [← show (1-P i) * step K σ = step K σ - P i * step K σ by
              rw [Matrix.sub_mul,one_mul],step,Matrix.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
          h i j,zero_mul,zero_mul]
      exact aux hs'
variable [DecidableEq I]

def slot (N : Type*) [DecidableEq N] (i : I) : Mat (N × I) :=
  diagonal fun x => if x.2 = i then 1 else 0

theorem pointers : Projective (slot (I := I) N) := by
  constructor
  · intro i
    rw [IsHermitian,slot,diagonal_conjTranspose]
    congr 1
    funext x
    simp [apply_ite star]
  · intro i
    rw [slot,diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · intro i j hij
    rw [slot,slot,diagonal_mul_diagonal]
    ext x y
    by_cases h : x.2 = i
    · simp [diagonal_apply,h,hij]
    · simp [diagonal_apply,h]
  · ext x y
    simp only [Matrix.sum_apply,slot,diagonal_apply,one_apply]
    by_cases h : x = y <;> simp [h]

theorem only_slot (K : I → Mat N) (ρ : Mat N) (i j : I) (hne : j ≠ i)
    (h : slot N i * record K ρ = record K ρ) :
    (ρ * ((K j)ᴴ * K j)).trace = 0 := by
  rw [← record_probability, ← h,ptraceA_apply]
  simp [slot,diagonal_mul,hne]

theorem no_single_slot (K : I → Mat N) (ρ : Mat N) {i j : I} (hne : i ≠ j)
    (hi : 0 < (ρ * ((K i)ᴴ * K i)).trace)
    (hj : 0 < (ρ * ((K j)ᴴ * K j)).trace) :
    ¬∃ l, slot N l * record K ρ = record K ρ := by
  rintro ⟨l,hl⟩
  by_cases h : i = l
  · subst l
    exact hj.ne' (only_slot K ρ i j hne.symm hl)
  · exact hi.ne' (only_slot K ρ l i h hl)

end
end FromAxioms.StableRecords
