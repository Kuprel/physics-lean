import FromAxioms.FiniteParticles

/-!
# Particle number estimates and bounded fermion creation

The bounds apply to arbitrary finite sums of Hilbert sectors. With
fermionic exchange the norm bound is uniform in the cutoff and yields
a continuous operator on the completed space.
-/
namespace FromAxioms.FockBounds
noncomputable section
open DiagonalEnergy FockSteps FiniteParticles
open scoped InnerProductSpace ENNReal

section Sums
variable {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)]

private theorem sumsq (f : lp G 2) :
    HasSum (fun n => ‖f n‖^2) (‖f‖^2) := by
  have hs := (memℓp_gen_iff (p := 2) (by norm_num)).mp f.property
  have hm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  have hh := hs.hasSum
  rw [← hm] at hh
  simpa using hh

private theorem tail (f : lp G 2) : Summable (fun n => ‖f (n+1)‖^2) ∧
    ‖f‖^2 = ‖f 0‖^2 + ∑' n, ‖f (n+1)‖^2 :=
  ⟨(sumsq f).summable.comp_injective Nat.succ_injective,
    (sumsq f).tsum_eq.symm.trans (sumsq f).summable.tsum_eq_zero_add⟩

private theorem right_shift (x y : lp G 2) {C : ℝ} (hc : 0 ≤ C) (hz : x 0 = 0)
    (h : ∀ n, ‖x (n+1)‖ ≤ C * ‖y n‖) : ‖x‖ ≤ C * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hs := (sumsq y).mul_left (C^2)
  rw [(tail x).2, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow]
  refine ((tail x).1.tsum_le_tsum ?_ hs.summable).trans_eq hs.tsum_eq
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) _

private theorem left_shift (x y : lp G 2) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, ‖x n‖ ≤ C * ‖y (n+1)‖) : ‖x‖ ≤ C * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, (tail y).2, mul_add]
  apply le_add_of_nonneg_of_le (by positivity)
  have hs := (tail y).1.hasSum.mul_left (C^2)
  refine (sumsq x).tsum_eq.symm.le.trans ((sumsq x).summable.tsum_le_tsum ?_
    hs.summable |>.trans_eq hs.tsum_eq)
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) _

end Sums

variable {M : Type*} {ε : ℂ} {N : ℕ} (h : Law ε) (v : Space M)

theorem cutoff_up (f : D M ε) (hf : Cut N f.val) :
    ‖create h v f‖ ≤ root N * ‖v‖ * ‖f‖ := by
  refine right_shift (create h v f).val f.val (mul_nonneg (positive N).le (norm_nonneg v)) rfl ?_
  intro n
  change ‖up h v n (f.val n)‖ ≤ root N * ‖v‖ * ‖f.val n‖
  rcases le_or_gt n N with hn | hn
  · apply (up_bound h v _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold root
    gcongr
  simp [hf n hn]

theorem cutoff_down (f : D M ε) (hf : Cut N f.val) :
    ‖annihilate v f‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ * ‖f‖ := by
  refine left_shift (annihilate v f).val f.val
    (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg v)) ?_
  intro n
  change ‖down v ε n (f.val (n+1))‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ * ‖f.val (n+1)‖
  by_cases hn : n+1 ≤ N
  · apply (down_bound v ε _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold root
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  simp [hf _ (lt_of_not_ge hn)]

theorem fermionic (f : D M (-1)) :
    ‖create fermi v f‖ ≤ ‖v‖ * ‖f‖ :=
  right_shift (create fermi v f).val f.val (norm_nonneg v) rfl
    (fun n => fermi_bound v (f.val n))

def Extends {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (S : Submodule ℂ H) (A : Module.End ℂ S) (C : ℝ) : Prop :=
  ∃ T : H →L[ℂ] H, (∀ x : S, T x.val = (A x).val) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖

private theorem continuous_extension {H : Type*} [NormedAddCommGroup H]
    [Module ℂ H] [IsBoundedSMul ℂ H] [CompleteSpace H] (S : Submodule ℂ H) (hd : Dense (S : Set H))
    (A : Module.End ℂ S) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C * ‖x‖) :
    ∃ T : H →L[ℂ] H, (∀ x : S, T x.val = (A x).val) ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have he : DenseRange S.subtype := by
    change DenseRange ((↑) : S → H)
    rw [DenseRange, Subtype.range_coe]
    exact hd
  let f := S.subtype.comp A
  exact ⟨f.extendOfNorm S.subtype, LinearMap.extendOfNorm_eq (f := f) he ⟨C,hC⟩,
    LinearMap.norm_extendOfNorm_apply_le (f := f) he C hC⟩

theorem bounded :
    Extends (FiniteParticles.domain M (-1)) (create fermi v) ‖v‖ :=
  continuous_extension (FiniteParticles.domain M (-1)) (dense M (-1)) (create fermi v) ‖v‖ (fermionic v)

end
end FromAxioms.FockBounds
