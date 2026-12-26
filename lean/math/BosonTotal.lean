import math.BosonSeries

/-!
# Coefficient uniqueness and totality of the exponential vectors
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

/-- Extract one power of t by successively removing the constant term.
The bound at t = 1 permits the limit under the sum, even for an
infinite fiber over the same exponent. -/
theorem fiber {X : Type*} (a : X → ℂ) (d : X → ℕ)
    (h : ∀ t : ℝ, HasSum (fun n => a n * (t:ℂ)^(d n)) 0) (k : ℕ) :
    HasSum (fun n => if d n = k then a n else 0) 0 := by
  let F (j : ℕ) (t : ℝ) (n : X) := if j ≤ d n then a n * (t:ℂ)^(d n-j) else 0
  have sa : Summable a := by simpa using (h 1).summable
  have bound (j : ℕ) {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ 1) (n : X) :
      ‖F j t n‖ ≤ ‖a n‖ := by
    unfold F
    split
    · rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hp ht)
    simp
  have constant (j : ℕ) (hj : ∀ t : ℝ, 0 < t → HasSum (F j t) 0) :
      HasSum (F j 0) 0 := by
    have point (n : X) : Tendsto (fun t => F j t n) (𝓝[>] (0:ℝ)) (𝓝 (F j 0 n)) := by
      apply Continuous.continuousWithinAt
      unfold F
      by_cases hn : j ≤ d n <;> simp only [hn,ite_true,ite_false] <;> fun_prop
    have ht := tendsto_tsum_of_dominated_convergence (f := F j) sa.norm point (by
      filter_upwards [self_mem_nhdsWithin,eventually_le_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono
        nhdsWithin_le_nhds] with t hp hu
      exact bound j (le_of_lt hp) hu)
    have eq : ∑' n, F j 0 n = 0 := tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t hp
        exact (hj t hp).tsum_eq.symm))
    exact eq ▸ (sa.norm.of_norm_bounded (bound j le_rfl zero_le_one)).hasSum
  have cut (j : ℕ) (t : ℝ) (n : X) :
      F j t n - F j 0 n = (t:ℂ) * F (j+1) t n := by
    rcases lt_trichotomy (d n) j with hn|hn|hn
    · simp [F,not_le.mpr hn,show ¬ j+1 ≤ d n by omega]
    · simp [F,hn]
    simp only [F,ite_eq_left hn.le,ite_eq_left (by omega : j+1 ≤ d n),ofReal_zero,
      zero_pow (by omega : d n - j ≠ 0),mul_zero,sub_zero]
    rw [show d n - j = (d n - (j+1))+1 by omega,pow_succ]
    ring
  have all (j : ℕ) : ∀ t : ℝ, 0 < t → HasSum (F j t) 0 := by
    induction j with
    | zero => intro t _; simpa [F] using h t
    | succ j ih =>
      intro t ht
      have hs := ((ih t ht).sub (constant j ih)).mul_left ((t:ℂ)⁻¹)
      simpa only [cut,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr ht.ne'),sub_zero,mul_zero] using hs
  convert! constant k (all k) using 1
  funext n
  rcases lt_trichotomy (d n) k with hn|hn|hn
  · simp [F,hn.ne,not_le.mpr hn]
  · simp [F,hn]
  simp [F,hn.ne',hn.le,show d n - k ≠ 0 by omega]
variable {ι : Type*} [Fintype ι]

theorem scale_mono [DecidableEq ι] (z : ι → ℂ) (i : ι) (t : ℂ) (n : Counts ι) :
    mono (fun j => z j * if j = i then t else 1) n = mono z n * t^(n i) := by
  simp only [mono,mul_pow,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Uniqueness of a power series in any finite number of variables. -/
theorem unique_coeff (a : Counts ι → ℂ) (h : ∀ z : ι → ℂ,
    HasSum (fun n => a n * mono z n) 0) (m : Counts ι) : a m = 0 := by
  classical
  have restrict (s : Finset ι) (z : ι → ℂ) :
      HasSum (fun n : Counts ι => if ∀ i ∈ s, n i = m i then a n * mono z n else 0) 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty => simpa using h z
    | @insert i s _ ih =>
      let b (n : Counts ι) := if ∀ j ∈ s, n j = m j then a n * mono z n else 0
      have hb (t : ℝ) : HasSum (fun n => b n * (t:ℂ)^(n i)) 0 := by
        convert! ih (fun j => z j * if j = i then (t:ℂ) else 1) using 1
        funext n
        simp only [b,scale_mono,ite_mul,zero_mul,mul_assoc]
      simpa only [b,Finset.forall_mem_insert,ite_and] using fiber b (· i) hb (m i)
  have he : ∀ n : Counts ι, (∀ i ∈ (Finset.univ : Finset ι), n i = m i) ↔ n = m := by
    intro n
    simp [funext_iff]
  have r := (restrict Finset.univ (fun _ => 1)).tsum_eq
  rw [tsum_eq_single m] at r
  · simpa [mono] using r
  intro n hn
  exact ite_eq_right ((he n).not.mpr hn)

/-- Expanding against an exponential vector evaluates the entire
generating function of the coordinates. -/
theorem evaluation (x : Fock ι) (z : ι → ℂ) :
    HasSum (fun n => (weight n * x n) * mono z n)
      ⟪exponential (fun i => conj (z i)),x⟫_ℂ := by
  convert! lp.hasSum_inner (𝕜 := ℂ) (exponential (fun i => conj (z i))) x using 1
  funext n
  simp [RCLike.inner_apply,entry,coeff,weight,mono]
  ring

theorem total : CyclicIsometry.Total (exponential (ι := ι)) := by
  intro x h
  apply lp.ext
  funext n
  have he := unique_coeff (fun m => weight m * x m) (fun z => by
    simpa only [h] using evaluation x z) n
  exact (mul_eq_zero.mp he).resolve_left (weight_ne n)


end
end Theory.FiniteBosons
