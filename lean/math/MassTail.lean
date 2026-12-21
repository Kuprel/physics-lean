import math.MassProbe

/-!
# Identification from a tail of the time lattice

Noisy asymptotics are not substituted for exact equality. If every
sample after some index on one arithmetic time lattice agrees, the
two positive mixtures have identical quadratic mass moments.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Real Topology

def shift (n : ℕ) (A : Reading) : Reading := fun f => A (fun z => z^n * f z)

theorem Positive.shifted {A : Reading} (p : Positive A) (n : ℕ) : Positive (shift n A) := by
  have v : Continuous (fun z : ℝ => z^n) := by fun_prop
  constructor
  · intro f g a b
    simp only [shift,mul_add]
    exact p.add (v.mul a) (v.mul b)
  · intro k f a
    simp only [shift,mul_left_comm _ k]
    exact p.mul _ (v.mul a)
  intro f g a b h
  apply p.mono (v.mul a) (v.mul b)
  intro x y
  exact mul_le_mul_of_nonneg_left (h _ y) (pow_nonneg y.1 _)

theorem tail_readings {A B : Reading} (a : Positive A) (b : Positive B)
    {n : ℕ} (h : ∀ m : ℕ, n ≤ m → A (fun x => x^m) = B (fun x => x^m))
    {f : ℝ → ℝ} (u : Continuous f) :
    shift n A f = shift n B f := by
  have e (k : ℕ) :
      shift n A (fun x => x^k) = shift n B (fun x => x^k) := by
    simpa only [shift,pow_add] using h (n+k) (Nat.le_add_right n k)
  have j : Tendsto (fun _ : ℕ => shift n A f) atTop (𝓝 (shift n B f)) := by
    apply transfer (A := fun _ => shift n A) (Eventually.of_forall fun _ => a.shifted n)
      (b.shifted n) _ u
    intro k
    rw [e]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds j

theorem tail_probe {A B : Reading} (a : Positive A) (b : Positive B)
    (h : ∀ᶠ m : ℕ in atTop, A (fun x => x^m) = B (fun x => x^m)) {c : ℝ} (p : 0 < c) :
    A (testFn c) = B (testFn c) := by
  obtain ⟨n,v⟩ := eventually_atTop.1 h
  let f := fun z => testFn c z / clamp c z^n
  have u : Continuous f := (test_cont c).div (by unfold clamp; fun_prop)
    (fun z => pow_ne_zero n (clamp_pos c z).ne')
  have e : (fun z => z^n * f z) = testFn c := by
    funext z
    rcases le_total (exp (-√c)) z with q|q
    · have k := (exp_pos _).trans_le q
      dsimp only [f]
      rw [show clamp c z = z by exact max_eq_left q,mul_div_cancel₀ _ (pow_ne_zero n k.ne')]
    have w : testFn c z = 0 := by
      rw [testFn,show clamp c z = exp (-√c) by exact max_eq_right q,log_exp,neg_neg,
        probe,Real.sq_sqrt p.le,sub_self,Real.sqrt_zero,mul_zero,zero_div]
    simp only [f,w,zero_div,mul_zero]
  simpa only [shift,e] using tail_readings a b v u

theorem common_moments {μ ν : Measure ℝ} {F G : ℝ → ℝ} (r : Law F μ) (s : Law G ν)
    {t : ℝ} (p : 0 < t)
    (h : ∀ᶠ n : ℕ in atTop, F ((n+1:ℝ)*t) = G ((n+1:ℝ)*t))
    {c : ℝ} (b : 0 < c) : quadraticMoment μ t c = quadraticMoment ν t c := by
  have q : ∀ᶠ n : ℕ in atTop, averaged μ t (fun x => x^n) = averaged ν t (fun x => x^n) := by
    filter_upwards [h] with n e
    rw [r.moment p,s.moment p,e]
  have v := tail_probe (r.positive p) (s.positive p) q b
  rw [r.average_test p b,s.average_test p b] at v
  exact mul_left_cancel₀ (div_pos area_pos (pow_pos p 2)).ne' v

end
end Theory.MassUV
