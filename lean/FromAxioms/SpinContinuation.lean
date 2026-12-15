import FromAxioms.Links

/-!
# Statistics by continuation of two-point functions

The argument uses a spin component with n spinor indices, where n is twice
the spin. Its two-point function on the boost orbit has the real boost law
exp(n t). Continue to imaginary rapidity -iπ for spacelike reversal and
-iπ/2 for positivity. The two spectral weights need not be equal in the
hypotheses and there is no assumption of a free mode expansion.
-/
namespace FromAxioms.SpinContinuation
open Complex Filter Topology SpinStatistics
noncomputable section

def endPoint : ℂ := -(Real.pi * Complex.I)
def middle : ℂ := endPoint / 2

/-- The connected analytic domain must contain both spacelike endpoints
and the imaginary-time midpoint. -/
structure Orbit (n : ℕ) (W : ℂ → ℂ) : Prop where
  analytic : ∃ U : Set ℂ, IsPreconnected U ∧ 0 ∈ U ∧ middle ∈ U ∧ endPoint ∈ U ∧
    AnalyticOnNhd ℂ W U
  boost : ∀ t : ℝ, W t = exp (n * (t : ℂ)) * W 0

theorem continuation {n : ℕ} {W : ℂ → ℂ} (h : Orbit n W) :
    W middle = exp (n * middle) * W 0 ∧ W endPoint = (-1)^n * W 0 := by
  obtain ⟨U,hu,h0,hm,he,ha⟩ := h.analytic
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have ha' : AnalyticOnNhd ℂ (fun z => exp (n * z) * W 0) U :=
    fun z _ => by fun_prop
  have eq := ha.eqOn_of_preconnected_of_frequently_eq ha' hu h0
    (ht.frequently (Eventually.of_forall h.boost).frequently)
  refine ⟨eq hm, ?_⟩
  rw [eq he]
  dsimp only
  rw [Complex.exp_nat_mul, endPoint, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- The exchange sign at spacelike separation is fixed by positivity of the sum
of the two spectral readings. -/
theorem statistics {n : ℕ} {W V : ℂ → ℂ} (hw : Orbit n W) (hv : Orbit n V)
    {a b : ℝ} (hn : 0 < a+b)
    (wa : W middle = a) (vb : V middle = b)
    {sign : ℝ} (hs : sign = 1 ∨ sign = -1)
    (locality : W 0 = (sign : ℂ) * V endPoint) :
    sign = (-1)^n ∧ a = b ∧ 0 < b := by
  have hc : (a : ℂ) = sign * ((-1 : ℂ)^n * b) := by
    rw [← wa,← vb,(continuation hw).1,(continuation hv).1,locality,(continuation hv).2]
    ring
  have eq : a = sign * ((-1 : ℝ)^n * b) := by exact_mod_cast hc
  rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ n with h|h <;>
    rw [h] at eq ⊢ <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-- The assignment to pairs of quanta, for every tensor rank. Here the
free-field decomposition permits the stronger conclusion about operators. -/
theorem pair_sign {K R : Type*} [Ring R] [Algebra ℂ R] (n : ℕ)
    (ad : K → R) (ζ : ℂ) (hr : ∀ k l, ad k * ad l + ζ • (ad l * ad k) = 0)
    (k l : K) (hp : ad k * ad l ≠ 0)
    (D : (Fin 4 → ℝ) → ℂ) (hd : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hD : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0) {W : ℂ → ℂ}
    (hw : Orbit n W) (h0 : W 0 ≠ 0)
    (hc : (‖κ‖ ^ 2 : ℝ) * D x * W 0 + ζ * (‖lam‖ ^ 2 : ℝ) * D (-x) * W endPoint = 0) :
    (∀ i j, ad j * ad i = ((-1 : ℂ)^n) • (ad i * ad j)) ∧ ‖κ‖ = ‖lam‖ := by
  rw [(continuation hw).2] at hc
  have h := Links.pair_swap_sign_is_spin_sum_parity ad ζ hr k l hp D hd x hx hD κ lam
    hfield ((-1)^n) (neg_one_pow_eq_or ℝ n)
  push_cast at h
  apply h
  apply mul_right_cancel₀ h0
  push_cast at hc
  linear_combination hc

end
end FromAxioms.SpinContinuation

