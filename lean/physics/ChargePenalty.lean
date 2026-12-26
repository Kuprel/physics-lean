import physics.ChargeWindows

/-!
# A positive charge penalty

Use a fixed finite window of the unsigned basis. A positive Boltzmann
factor suppresses deviations in the five charges. Two finite-rank
inequalities compare its sum directly to counts in smaller windows.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real
open scoped Classical

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {q : QuantumNumbers} {δ d t r : ℝ}

def deviation (N : ℕ) (q : QuantumNumbers) :=
  ∑ i, |(q i:ℝ)/(2*(N:ℝ)^2) - AdSCharges.density i|

theorem deviation_nonneg (N : ℕ) (q : QuantumNumbers) : 0 ≤ deviation N q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem inside_cost (a : window N δ q) : deviation N q ≤ 5*δ := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)).trans
  simp

theorem outside_cost (a : ¬window N δ q) : δ < deviation N q := by
  unfold window at a
  push Not at a
  obtain ⟨i,b⟩ := a
  exact b.trans_le (Finset.single_le_sum (f := fun j =>
    |(q j:ℝ)/(2*(N:ℝ)^2) - AdSCharges.density j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

def Z (f : localFinite Q) (u : 0 < d) (t : ℝ) (N : ℕ) : ℝ :=
  if n : 2 ≤ N then ∑ v ∈ members f n u, growth (-t*deviation N (Q N v)) N else 0

@[simp] theorem baseline (f : localFinite Q) (u : 0 < d) (n : 2 ≤ N) :
    Z f u 0 N = count Q N d := by
  simp [Z,n,growth,card_members]

theorem truncated (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (l : δ ≤ d) (u : 0 < d) :
    (members f n u).filter (fun v => window N δ (Q N v)) = members f n b := by
  ext v
  rw [Finset.mem_filter,mem_members,mem_members]
  exact ⟨And.right,fun a => ⟨wider l a,a⟩⟩

theorem lower (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (l : δ ≤ d)
    (u : 0 < d) (p : 0 ≤ t) :
    (count Q N δ:ℝ)*growth (-t*(5*δ)) N ≤ Z f u t N := by
  rw [Z,dite_eq_left n,← card_members f n b]
  calc
    _ = ∑ _v ∈ members f n b, growth (-t*(5*δ)) N := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ members f n b, growth (-t*deviation N (Q N v)) N :=
      Finset.sum_le_sum fun v hv => growth_le
        (mul_le_mul_of_nonpos_left (inside_cost ((mem_members _ _ _ _).mp hv))
          (neg_nonpos.mpr p)) _
    _ ≤ _ := by
      rw [← truncated f n b l u]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => (growth_pos _ _).le

theorem upper (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (l : δ ≤ d)
    (u : 0 < d) (p : 0 ≤ r) (e : r ≤ t) :
    Z f u t N ≤ count Q N δ + growth (-(t-r)*δ) N * Z f u r N := by
  rw [Z,Z,dite_eq_left n,dite_eq_left n,Finset.mul_sum]
  have k : (count Q N δ : ℝ) = ∑ v ∈ members f n u,
      (if window N δ (Q N v) then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter,truncated f n b l u,Finset.sum_const,nsmul_eq_mul,
      mul_one,card_members]
  rw [k,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split
  · apply le_add_of_le_of_nonneg _ (mul_pos (growth_pos _ _) (growth_pos _ _)).le
    have a := growth_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p.trans e))
      (deviation_nonneg N (Q N v))) N
    simpa only [growth,zero_mul,exp_zero] using a
  next h =>
    rw [zero_add,← growth_add]
    apply growth_le
    linarith only [mul_le_mul_of_nonneg_left (outside_cost h).le (sub_nonneg.mpr e)]

end
end Theory.ChargeGrowth
