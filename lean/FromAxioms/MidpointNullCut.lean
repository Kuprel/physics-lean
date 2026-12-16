import FromAxioms.ModularMidpoint
import FromAxioms.LocalNullEntropy

/-!
# Passage from three cuts to the local energy bound

Only the limiting entropy needs two derivatives. At each separation
the approximants may be different. It suffices to approximate the
right entropy at the earliest cut from above and the middle entropy
and the total entropy drop from below.
-/
namespace FromAxioms.CutEntropy
open MeasureTheory Filter Topology Set Real
noncomputable section

theorem midpoint_second {D V : ℝ → ℝ} {k : ℝ}
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt D (V t) t) (hv : HasDerivAt V k 0)
    (mid : ∀ᶠ t in 𝓝[>] (0:ℝ), 2*D 0 ≤ D (-t) + D t) : 0 ≤ k := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  let G := fun t => D (-t) + D t
  let W := fun t => -V (-t) + V t
  let F := fun t => if t ≤ 0 then G t else max (2*D 0) (G t)
  have eq : F =ᶠ[𝓝 0] G := by
    filter_upwards [eventually_nhdsWithin_iff.mp mid] with t ht
    unfold F
    split_ifs with h
    · rfl
    exact max_eq_right (ht (lt_of_not_ge h))
  have der : ∀ᶠ t in 𝓝 0, HasDerivAt F (W t) t := by
    filter_upwards [hd,neg.eventually hd,eventually_eventually_nhds.mpr eq] with t hp hn he
    refine HasDerivAt.congr_of_eventuallyEq (f:=G) ?_ he
    simpa only [W,G,Function.comp_def,Pi.add_apply,mul_neg,mul_one] using!
      (hn.comp t (hasDerivAt_id' t).neg).add hp
  have h : HasDerivAt W (2*k) 0 := by
    have e := (hv.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)).neg.add hv
    simpa only [W,Function.comp_def,Pi.add_apply,Pi.neg_apply,mul_neg,mul_one,neg_neg,
      two_mul] using! e
  have pos : 0 ≤ 2*k := by
    refine second der h ?_
    intro t ht
    rcases ht.eq_or_lt with e|e
    · simp [← e]
    simp only [F,W,G,le_refl,if_true,if_neg e.not_ge,neg_zero,neg_add_cancel,mul_zero,add_zero]
    rw [← two_mul]
    exact le_max_left _ _
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One-sided approximation at a fixed triple of cuts. The ε bounds
are only on the values, with no uniformity in separation or area. -/
def Approximable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : Motion H) (x : H) (R L : ℝ → ℝ),
    Nonempty (Motion.Regular A x R L h) ∧ R (-h) ≤ D (-h)+ε ∧
    D 0 ≤ R 0+ε ∧ D (-h) - D h ≤ R (-h) - R h + ε

theorem Approximable.midpoint {D : ℝ → ℝ} {h : ℝ} (B : Approximable H D h) :
    2*D 0 ≤ D (-h) + D h := by
  by_contra! hn
  obtain ⟨A,x,R,L,⟨b⟩,u,v,w⟩ := B ((2*D 0 - (D (-h)+D h))/6) (by linarith)
  linarith [b.midpoint]

theorem smooth_bound {ℏ a b u σ : ℝ} {D F S V : ℝ → ℝ} (flux : Continuous F)
    (rel : D =ᶠ[𝓝 0] fun t => boost F ℏ a b u t - S t)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt S (V t) t) (hv : HasDerivAt V σ 0)
    (approx : ∀ᶠ h in 𝓝[>] (0:ℝ), Approximable H D h) : σ ≤ 2*π/ℏ*F 0 := by
  have d : ∀ᶠ t in 𝓝 0, HasDerivAt D (rate F ℏ b u t - V t) t := by
    filter_upwards [hd,eventually_eventually_nhds.mpr rel] with t ht he
    exact ((boost_diff flux ℏ a b u t).sub ht).congr_of_eventuallyEq he
  exact sub_nonneg.mp (midpoint_second d ((rate_diff flux ℏ b u).sub hv)
    (approx.mono fun _ h => h.midpoint))
variable {X : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableAdd X]
    [TopologicalSpace X] {m : Measure X} [m.IsAddRightInvariant] [SFinite m]
    {K : X → X → ℝ} {g : X → ℝ} {x : X} {P : ℝ → Set X} {σ T : X → ℝ}
    {S₂ : ℝ → ℝ}

/-- The area limit holds for regular densities and an integrable
bound in transverse separation, as in LocalNullEntropy. Only the
limiting state is tested for a second variation. -/
theorem approximated_qnec {ℏ : ℝ} {F S V : ℝ → ℝ → ℝ}
    (B : Patches m x P)
    (hc : ContinuousAt σ x) (ht : ContinuousAt T x)
    (hi : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn σ (P A) m ∧ IntegrableOn T (P A) m)
    (hk : Measurable (Function.uncurry K)) (hg : Integrable g m)
    (dom : ∀ z y, ‖K z y‖ ≤ g (y-z))
    (h : ∀ᶠ A in 𝓝[>] (0:ℝ), S₂ A = (∫ y in P A, σ y ∂m) +
      ∫ p in P A ×ˢ P A, K p.1 p.2 ∂m.prod m)
    (data : ∀ᶠ A in 𝓝[>] (0:ℝ), Continuous (F A) ∧ F A 0 = (∫ y in P A, T y ∂m) ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (S A) (V A t) t) ∧ HasDerivAt (V A) (S₂ A) 0 ∧
      ∃ a b u : ℝ, ∃ D : ℝ → ℝ, (D =ᶠ[𝓝 0] fun t => boost (F A) ℏ a b u t - S A t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Approximable H D t) :
    Tendsto (fun A => S₂ A/A) (𝓝[>] 0) (𝓝 (σ x)) ∧ σ x ≤ 2*π*T x/ℏ := by
  have l := variation_limit B hc (hi.mono fun _ he => he.1) hk hg dom h
  have r := (B.mean ht (hi.mono fun _ he => he.2)).const_mul (2*π/ℏ)
  refine ⟨l,?_⟩
  rw [div_mul_eq_mul_div] at r
  apply le_of_tendsto_of_tendsto l r
  filter_upwards [data,self_mem_nhdsWithin] with A ha hp
  obtain ⟨cf,hf,hd,h₂,a,b,u,D,rel,approx⟩ := ha
  rw [← mul_div_assoc,← hf]
  exact div_le_div_of_nonneg_right (smooth_bound cf rel hd h₂ approx) (le_of_lt hp)
end
end FromAxioms.CutEntropy
