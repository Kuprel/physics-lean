import math.LineGaussians

/-!
# Gaussian packets with complex linear and quadratic phase are Schwartz
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

variable {A B C : ℂ}

theorem peak {a : ℝ} (ha : 0 < a) (d x : ℝ) :
    -a * x^2 + d*x ≤ d^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*a*x-d)]

theorem packet_norm (A B C : ℂ) (x : ℝ) :
    ‖packet A B C x‖ = ‖C‖ * Real.exp (A.re/2*x^2 + B.re*x) := by
  rw [packet,norm_mul,norm_exp,polynomial,← ofReal_pow,add_re,mul_re,mul_re]
  simp only [ofReal_re,ofReal_im,mul_zero,sub_zero]
  simp

theorem weight_bound (hA : A.re < 0) (B C : ℂ) (D : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ x : ℝ, Real.exp (D * |x|) * ‖packet A B C x‖ ≤ K := by
  let d := D + |B.re|
  let a := -A.re/2
  have ha : 0 < a := by unfold a; linarith
  refine ⟨‖C‖ * Real.exp (d^2/(4*a)),by positivity,fun x => ?_⟩
  rw [packet_norm,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  apply le_trans _ (peak ha d |x|)
  rw [sq_abs]
  unfold a d
  linarith [show B.re * x ≤ |B.re| * |x| by rw [← abs_mul]; apply le_abs_self]

theorem decay (hA : A.re < 0) (B C : ℂ) (k : ℕ) :
    ∃ K : ℝ, ∀ x : ℝ, ‖x‖^k * ‖packet A B C x‖ ≤ K := by
  obtain ⟨K,_,h⟩ := weight_bound hA B C 1
  refine ⟨k.factorial * K,fun x => ?_⟩
  have hx := h x
  rw [one_mul] at hx
  rw [Real.norm_eq_abs]
  have ht := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg x) k)
  apply (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
  rw [mul_comm _ (k.factorial:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)


/-- Polynomial multiples, generated without choosing a polynomial basis. -/
inductive Generated (g : ℝ → ℂ) : (ℝ → ℂ) → Prop
  | base : Generated g g
  | add {f h} : Generated g f → Generated g h → Generated g (fun x => f x + h x)
  | scale (c : ℂ) {f} : Generated g f → Generated g (fun x => c * f x)
  | coord {f} : Generated g f → Generated g (fun x => (x:ℂ) * f x)

namespace Generated
variable {f g : ℝ → ℂ}

theorem diff (h : Generated g f) (hg : Differentiable ℝ g) : Differentiable ℝ f := by
  induction h with
  | base => exact hg
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.const_mul c
  | coord _ a => exact ofRealCLM.differentiable.mul a

theorem closed (h : Generated g f) (hg : Differentiable ℝ g) (hd : Generated g (deriv g)) :
    Generated g (deriv f) := by
  induction h with
  | base => exact hd
  | @add f h a b i j =>
    rw [show deriv (fun x => f x + h x) = fun x => deriv f x + deriv h x from
      funext fun x => deriv_add (a.diff hg x) (b.diff hg x)]
    exact i.add j
  | @scale c f a i =>
    rw [show deriv (fun x => c * f x) = fun x => c * deriv f x from
      funext fun x => deriv_const_mul _ (a.diff hg x)]
    exact i.scale _
  | @coord f a i =>
    have e : deriv (fun x : ℝ => (x:ℂ) * f x) = fun x => f x + (x:ℂ) * deriv f x := by
      funext x
      simpa using! (((hasDerivAt_id' x).ofReal_comp).mul (a.diff hg x).hasDerivAt).deriv
    rw [e]
    exact a.add i.coord

theorem bounds (h : Generated g f)
    (hb : ∀ k : ℕ, ∃ K : ℝ, ∀ x : ℝ, ‖x‖^k * ‖g x‖ ≤ K) (k : ℕ) :
    ∃ K : ℝ, ∀ x : ℝ, ‖x‖^k * ‖f x‖ ≤ K := by
  induction h generalizing k with
  | base => exact hb k
  | add _ _ a b =>
    obtain ⟨K,hK⟩ := a k
    obtain ⟨L,hL⟩ := b k
    refine ⟨K+L,fun x => ?_⟩
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    rw [mul_add]
    exact add_le_add (hK x) (hL x)
  | scale c _ a =>
    obtain ⟨K,hK⟩ := a k
    refine ⟨‖c‖*K,fun x => ?_⟩
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)
  | coord _ a =>
    obtain ⟨K,hK⟩ := a (k+1)
    refine ⟨K,fun x => ?_⟩
    rw [norm_mul,norm_real,← mul_assoc,← pow_succ]
    exact hK x

end Generated

def schwartz (A B C : ℂ) (ha : A.re < 0) : 𝓢(ℝ,ℂ) where
  toFun := packet A B C
  smooth' := packet_smooth A B C
  decay' k n := by
    have hd : Generated (packet A B C) (deriv (packet A B C)) := by
      rw [show deriv (packet A B C) = fun x : ℝ => A * ((x:ℂ) * packet A B C x) +
        B * packet A B C x by funext x; rw [packet_deriv]; ring]
      exact (.add (.scale _ (.coord .base)) (.scale _ .base))
    have he : Generated (packet A B C) (iteratedDeriv n (packet A B C)) := by
      induction n with
      | zero => rw [iteratedDeriv_zero]; exact .base
      | succ n ih =>
        rw [iteratedDeriv_succ]
        exact ih.closed ((packet_smooth A B C).differentiable (by simp)) hd
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact he.bounds (decay ha B C) k



end
end Theory.Oscillator
