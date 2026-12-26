import math.Thermal

/-!
# Exact errors for truncating a thermal mode

Keep levels zero through N, then renormalize. The omitted probability
is exactly the largest possible bias of any readout in [0,1]. The number
operator is unbounded, and has a different error.
-/
namespace Theory.ModeCutoff
open Real Thermal Filter Topology Set
noncomputable section

def tail (x : ℝ) (N : ℕ) := exp (-x) ^ (N+1)
def levels (ε k T : ℝ) (N : ℕ) :=
  gibbs (fun j : Fin (N+1) => (j : ℝ) * ε) k T

variable {x ε k T : ℝ}

theorem tail_pos (x : ℝ) (N : ℕ) : 0 < tail x N := pow_pos (exp_pos _) _

theorem tail_lt_one (hx : 0 < x) (N : ℕ) : tail x N < 1 :=
  pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)) (Nat.succ_ne_zero _)

theorem tail_limit (hx : 0 < x) : Tendsto (tail x) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).comp (tendsto_add_atTop_nat 1)

theorem retained (x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, modeWeight x i = 1 - exp (-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,modeWeight,pow_succ]
    ring

theorem weight_eq (hx : 0 < ε/(k*T)) (N : ℕ) (j : Fin (N+1)) :
    levels ε k T N j = modeWeight (ε/(k*T)) j / (1 - tail (ε/(k*T)) N) := by
  rw [levels,gibbs_mode_levels ε k T hx,retained,tail]

theorem split (hx : 0 < ε/(k*T)) (N : ℕ) (f : ℕ → ℝ)
    (hf : Summable fun n => modeWeight (ε/(k*T)) n * f n) :
    let x := ε/(k*T)
    ∑' n, modeWeight x n * f n =
      (1-tail x N) * ∑ j : Fin (N+1), levels ε k T N j * f j +
      tail x N * ∑' n, modeWeight x n * f (n+(N+1)) := by
  intro x
  rw [← hf.sum_add_tsum_nat_add (N+1),Finset.mul_sum,← tsum_mul_left]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun i => modeWeight x i * f i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [weight_eq hx,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr (tail_lt_one hx N)).ne']
  · apply tsum_congr
    intro n
    rw [modeWeight,modeWeight,pow_add]
    unfold tail x
    ring

/-- The sharp error bound for every bounded readout and the exact
readout that attains it. The sequence on the left is the finite Gibbs law. -/
theorem sharp (hx : 0 < ε/(k*T)) (N : ℕ) :
    IsGreatest {r : ℝ | ∃ f : ℕ → ℝ, (∀ i, f i ∈ Icc 0 1) ∧
      r = |(∑ j : Fin (N+1), levels ε k T N j * f j) -
        ∑' n, modeWeight (ε/(k*T)) n * f n|} (tail (ε/(k*T)) N) := by
  let x := ε/(k*T)
  have law := (mode_sums hx).1
  have pos (n) : 0 ≤ modeWeight x n :=
    mul_nonneg (sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le)
      (pow_nonneg (exp_pos _).le _)
  have bd (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Icc 0 1) :
      Summable (fun n => modeWeight x n * f n) ∧
      (∑' n, modeWeight x n * f n) ∈ Icc 0 1 := by
    have ge (n) := mul_nonneg (pos n) (hf n).1
    have le (n) := mul_le_of_le_one_right (pos n) (hf n).2
    have hs := Summable.of_nonneg_of_le ge le law.summable
    exact ⟨hs,tsum_nonneg ge,(hs.tsum_le_tsum le law.summable).trans_eq law.tsum_eq⟩
  have mass : ∑ j : Fin (N+1), levels ε k T N j = 1 := gibbs_sum _ _ _
  constructor
  · let f := fun i : ℕ => if i < N+1 then (1:ℝ) else 0
    have hf (i) : f i ∈ Icc 0 1 := by simp [f]; split <;> simp
    refine ⟨f,hf,?_⟩
    have top : ∑ j : Fin (N+1), levels ε k T N j * f j = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) mass
      rw [show f i = 1 from ite_eq_left i.isLt,mul_one]
    have bottom (i : ℕ) : f (i+(N+1)) = 0 := ite_eq_right (by omega)
    rw [split hx N f (bd f hf).1,top]
    simp only [bottom,mul_zero,tsum_zero,add_zero,mul_one,sub_sub_cancel]
    exact (abs_of_pos (tail_pos _ _)).symm
  · rintro _ ⟨f,hf,rfl⟩
    rw [split hx N f (bd f hf).1]
    let a := ∑ j : Fin (N+1), levels ε k T N j * f j
    let b := ∑' n, modeWeight x n * f (n+(N+1))
    have ha : a ∈ Icc (0:ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (gibbs_pos _ _ _ _).le (hf j).1),?_⟩
      exact (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right
        (show 0 ≤ levels ε k T N j from (gibbs_pos _ _ _ _).le) (hf j).2).trans_eq mass
    have hb : b ∈ Icc (0:ℝ) 1 := (bd _ (fun i => hf (i+(N+1)))).2
    change |a - ((1-tail x N)*a + tail x N*b)| ≤ tail x N
    rw [show a - ((1-tail x N)*a + tail x N*b) = tail x N * (a-b) by ring,
      abs_mul,abs_of_pos (tail_pos x N)]
    exact mul_le_of_le_one_right (tail_pos x N).le
      (abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩)

/-- The unbounded number observable has a larger and still exact error. -/
theorem mean_error (hx : 0 < ε/(k*T)) (N : ℕ) :
    let x := ε/(k*T)
    1/(exp x-1) - (∑ j : Fin (N+1), (j:ℝ) * levels ε k T N j) =
      (N+1:ℝ) * tail x N / (1-tail x N) := by
  intro x
  obtain ⟨mass,mean⟩ := mode_sums hx
  have hs : HasSum (fun i : ℕ => modeWeight x i * (i:ℝ)) (1/(exp x-1)) := by
    simpa only [mul_comm] using mean
  have sh : HasSum (fun i : ℕ => modeWeight x i * ((i+(N+1):ℕ):ℝ))
      (1/(exp x-1) + (N+1:ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,one_mul] using
      hs.add (mass.mul_right (N+1:ℝ))
  have h := split hx N (fun i => (i:ℝ)) hs.summable
  dsimp only at h
  rw [hs.tsum_eq,sh.tsum_eq] at h
  simp_rw [mul_comm (levels ε k T N _)] at h
  apply (eq_div_iff (sub_pos.mpr (tail_lt_one hx N)).ne').mpr
  linarith only [h]

/-- Exact minimum accuracy for a specified cutoff. -/
theorem tolerance_iff (hx : 0 < ε/(k*T)) (N : ℕ) (δ : ℝ) :
    (∀ f : ℕ → ℝ, (∀ i, f i ∈ Icc 0 1) →
      |(∑ j : Fin (N+1), levels ε k T N j * f j) -
        ∑' n, modeWeight (ε/(k*T)) n * f n| ≤ δ) ↔ tail (ε/(k*T)) N ≤ δ := by
  obtain ⟨⟨f,hf,he⟩,bound⟩ := sharp hx N
  exact ⟨fun h => he.trans_le (h f hf),fun h g hg => (bound ⟨g,hg,rfl⟩).trans h⟩

/-- Robustness to a preparation error. The first term is sharp when the
finite Gibbs law is exact. The other term comes from excess free energy. -/
theorem stability (he : 0 < ε) (hk : 0 < k) (ht : 0 < T) (N : ℕ)
    (p : Fin (N+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Icc 0 1) :
    let E := fun i : Fin (N+1) => (i:ℝ)*ε
    let q := levels ε k T N
    let gap := meanEnergy E p - meanEnergy E q - T * (Shannon.shannon k p - Shannon.shannon k q)
    |(∑ i : Fin (N+1), p i * f i) - ∑' n, modeWeight (ε/(k*T)) n * f n| ≤
      tail (ε/(k*T)) N + √(gap / (2*k*T)) := by
  intro E q gap
  rw [add_comm (tail _ _)]
  refine (abs_sub_le _ (∑ i : Fin (N+1), q i * f i) _).trans (add_le_add ?_ ?_)
  · have hq : ∑ i, q i = 1 := gibbs_sum _ _ _
    refine ((ClassicalContinuity.variation_sharp one hq).2
      ⟨fun i => f i,fun i => hf i,rfl⟩).trans (le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact gibbs_stability E p hk ht hp one
  · exact (sharp (ε := ε) (k := k) (T := T) (by positivity) N).2 ⟨f,hf,rfl⟩

private theorem log_weight (hx : 0 < x) (n : ℕ) :
    log (modeWeight x n) = log (1-exp (-x)) - (n:ℝ)*x := by
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  rw [modeWeight,log_mul h.ne' (pow_pos (exp_pos _) n).ne',log_pow,log_exp,mul_neg]
  ring

/-- Shannon entropy of the unbounded law in nats, including summability. -/
theorem entropy (hx : 0 < x) :
    HasSum (fun n => -(modeWeight x n * log (modeWeight x n)))
      (x * (1/(exp x-1)) - log (1-exp (-x))) := by
  obtain ⟨mass,mean⟩ := mode_sums hx
  have sum := (mean.mul_left x).sub (mass.mul_left (log (1-exp (-x))))
  rw [mul_one] at sum
  refine sum.congr_fun fun n => ?_
  rw [log_weight hx]
  ring

private theorem finite_entropy (hx : 0 < ε/(k*T)) (N : ℕ) :
    let x := ε/(k*T)
    let q := levels ε k T N
    Shannon.shannon 1 q = x * (∑ j : Fin (N+1), (j:ℝ)*q j) -
      log (1-exp (-x)) + log (1-tail x N) := by
  intro x q
  have one : ∑ i, q i = 1 := gibbs_sum _ _ _
  have logs (i : Fin (N+1)) :
      log (q i) = log (1-exp (-x)) - (i:ℝ)*x - log (1-tail x N) := by
    have h := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    have pos : 0 < modeWeight x i := mul_pos h (pow_pos (exp_pos _) _)
    rw [show q i = _ from weight_eq hx N i,
      log_div pos.ne' (sub_pos.mpr (tail_lt_one hx N)).ne',log_weight hx]
  have eq : ∑ i, q i * log (q i) =
      (log (1-exp (-x)) - log (1-tail x N)) * ∑ i, q i -
        x * ∑ i : Fin (N+1), (i:ℝ)*q i := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [logs]; ring
  unfold Shannon.shannon
  rw [eq,one]
  ring

/-- The entropy loss separates into normalization and number errors. -/
theorem entropy_error (hx : 0 < ε/(k*T)) (N : ℕ) :
    let x := ε/(k*T)
    (∑' n, -(modeWeight x n * log (modeWeight x n))) -
        Shannon.shannon 1 (levels ε k T N) =
      x * ((N+1:ℝ)*tail x N / (1-tail x N)) - log (1-tail x N) := by
  intro x
  rw [(entropy hx).tsum_eq,finite_entropy hx]
  have eq := mean_error hx N
  dsimp only at eq
  rw [← eq]
  ring

theorem entropy_limit (hx : 0 < ε/(k*T)) :
    let x := ε/(k*T)
    Tendsto (fun N => Shannon.shannon 1 (levels ε k T N)) atTop
      (𝓝 (∑' n, -(modeWeight x n * log (modeWeight x n)))) := by
  intro x
  have last := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (tail_limit hx)).log
    (by simp)
  rw [sub_zero,log_one] at last
  have h := (((modeMean_eq_gibbs_limit ε k T hx).const_mul x).sub_const
    (log (1-exp (-x)))).add last
  rw [add_zero] at h
  rw [(entropy hx).tsum_eq]
  exact h.congr fun N => (finite_entropy hx N).symm

end
end Theory.ModeCutoff
