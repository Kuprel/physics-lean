import math.QuadraticCyclic

/-!
# Recovering creation matrix elements from discrete rotation samples

Only two phases and angles ±1/(n+1) are needed. The samples
accumulate at zero, so the scalar derivatives there are determined.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary Filter Topology
open scoped InnerProductSpace ComplexConjugate

def angle (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem sample_rate {v w : ℝ → ℂ} {a b : ℂ} (h : HasDerivAt v a 0) (k : HasDerivAt w b 0)
    (e : ∀ n, v (angle n) = w (angle n)) : a = b := by
  have t : Tendsto angle atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n =>
      show 0 < angle n by unfold angle; positivity⟩
  have d : v 0 = w 0 := tendsto_nhds_unique
    (h.continuousAt.tendsto.comp (t.mono_right nhdsWithin_le_nhds))
    ((k.continuousAt.tendsto.comp (t.mono_right nhdsWithin_le_nhds)).congr'
      (Eventually.of_forall fun n => (e n).symm))
  apply tendsto_nhds_unique (h.tendsto_slope_zero_right.comp t)
  apply (k.tendsto_slope_zero_right.comp t).congr'
  filter_upwards with n
  simp only [Function.comp_apply,zero_add,e,d]

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  (m : Model t x f) (n : Model u x' g)

def Basic (j : Test I) : Prop := ∃ z a k, (a = 1 ∨ a = Complex.I) ∧
  j.1 = single z a ∧ |j.2| = angle k

theorem Basic.reverse {j : Test I} (h : Basic j) : Basic (QuadraticWords.reverse j) := by
  obtain ⟨z,a,k,p,q,v⟩ := h
  exact ⟨z,a,k,p,q,(abs_neg _).trans v⟩

theorem basic_sample (z : Fin 2 → I) {a : ℂ} (v : a = 1 ∨ a = Complex.I) (k : ℕ) :
    Basic (single z a,angle k) :=
  ⟨z,a,k,v,rfl,abs_of_nonneg (show 0 ≤ angle k by unfold angle; positivity)⟩

theorem sampled_creation (p : Prep I) (z : Fin 2 → I) (y : K) (y' : E)
    (h : ∀ a : ℂ, a = 1 ∨ a = Complex.I → ∀ k,
      ⟪m.observe (single z a,angle k) (f p),y⟫_ℂ =
        ⟪n.observe (single z a,angle k) (g p),y'⟫_ℂ) :
    ⟪create z f p,y⟫_ℂ = ⟪create z g p,y'⟫_ℂ := by
  have r (a : ℂ) (c : a = 1 ∨ a = Complex.I) :=
    sample_rate ((m.differentiate z a p).inner ℂ (hasDerivAt_const (0:ℝ) y))
      ((n.differentiate z a p).inner ℂ (hasDerivAt_const (0:ℝ) y')) (h a c)
  have d := r 1 (Or.inl rfl)
  have q := r Complex.I (Or.inr rfl)
  simp only [inner_smul_left,inner_add_left,map_one,map_neg,Complex.conj_I,neg_neg,one_mul,
    inner_zero_right,zero_add] at d q
  have d' := mul_left_cancel₀ Complex.I_ne_zero d
  have q' := mul_left_cancel₀ Complex.I_ne_zero q
  apply mul_left_cancel₀ (show 2*Complex.I ≠ 0 by simp)
  linear_combination Complex.I * d' - q'

end
end Theory.QuadraticWords
