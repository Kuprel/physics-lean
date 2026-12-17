import FromAxioms.MidpointNullCut

/-!
# Local QNEC by upper second differences

Use the vacuum boost minus relative entropy as the subtracted entropy.
The cut is displaced on a patch of transverse area A. For fixed A we
first take the upper symmetric second derivative, then shrink the patch.
The resulting inequality requires neither a kernel representation of the
entropy Hessian nor the existence of a second derivative of the state.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open Filter Topology Real MeasureTheory Set

def curvature (S : ℝ → ℝ) (h : ℝ) := (S (-h) + S h - 2*S 0) / h^2

theorem curvature_limit {S V : ℝ → ℝ} {k : ℝ}
    (d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt S (V t) t)
    (e : HasDerivAt V k 0) :
    Tendsto (curvature S) (𝓝[>] 0) (𝓝 k) := by
  let G := fun t => S (-t) + S t - 2*S 0
  let W := fun t => -V (-t) + V t
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have dg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt G (W t) t := by
    filter_upwards [d,neg.eventually d] with t ht hn
    simpa only [W,G,Function.comp_def,Pi.add_apply,mul_neg,mul_one] using!
      ((hn.comp t (hasDerivAt_id' t).neg).add ht).sub_const (2*S 0)
  have dw : HasDerivAt W (2*k) 0 := by
    have p := (e.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)).neg.add e
    simpa only [W,Function.comp_def,Pi.add_apply,Pi.neg_apply,mul_neg,mul_one,neg_neg,
      two_mul] using! p
  have sq (t : ℝ) : HasDerivAt (fun x => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  change Tendsto (fun t => G t/t^2) _ _
  apply HasDerivAt.lhopital_zero_nhdsGT (dg.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall sq)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (ne_of_gt ht)
  · have g0 : G 0 = 0 := by simp [G,two_mul]
    simpa only [g0] using dg.self_of_nhds.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · simpa using (sq 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have l := dw.tendsto_slope_zero_right.div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at l
  refine l.congr fun t => ?_
  rw [zero_add,show W 0 = 0 by simp [W],sub_zero,smul_eq_mul]
  ring

theorem subtracted_le {F D S : ℝ → ℝ} {ℏ a b u : ℝ}
    (rel : D =ᶠ[𝓝 0] fun t => boost F ℏ a b u t - S t)
    (mid : ∀ᶠ h in 𝓝[>] (0:ℝ), 2*D 0 ≤ D (-h) + D h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), curvature S h ≤ curvature (boost F ℏ a b u) h := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [mid,(rel.and (neg.eventually rel)).filter_mono nhdsWithin_le_nhds]
    with h hm hr
  rw [rel.self_of_nhds,hr.1,hr.2] at hm
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {x : X} {P : ℝ → Set X} {T : X → ℝ}
    {ℏ : ℝ} {F S D : ℝ → ℝ → ℝ}

/-- The two nested eventual bounds express the iterated upper limit
without imposing a finite lower bound on the difference quotients. -/
theorem upper_qnec (B : Patches m x P) (ht : ContinuousAt T x)
    (data : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn T (P A) m ∧
      Continuous (F A) ∧ F A 0 = (∫ y in P A, T y ∂m) ∧
      (∃ a b u, D A =ᶠ[𝓝 0] fun t => boost (F A) ℏ a b u t - S A t) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), 2*D A 0 ≤ D A (-h) + D A h)
    {c : ℝ} (hc : 2*π*T x/ℏ < c) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), curvature (S A) h / A < c := by
  have l := (B.mean ht (data.mono fun _ h => h.1)).const_mul (2*π/ℏ)
  rw [div_mul_eq_mul_div] at l
  filter_upwards [data,l.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with A ha hb hp
  obtain ⟨_,cf,hf,⟨a,b,u,rel⟩,mid⟩ := ha
  rw [← mul_div_assoc,← hf] at hb
  have lim := (curvature_limit (.of_forall (boost_diff cf ℏ a b u))
    (rate_diff cf ℏ b u)).div_const A
  filter_upwards [subtracted_le rel mid,lim.eventually (gt_mem_nhds hb)] with h le lt
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right le (le_of_lt hp)) lt

/-- When the iterated limit exists it obeys the same local bound. -/
theorem of_upper {S₂ : ℝ → ℝ} {σ q : ℝ}
    (h : ∀ c > q, ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), curvature (S A) r/A < c)
    (lim : ∀ᶠ A in 𝓝[>] (0:ℝ), Tendsto (curvature (S A)) (𝓝[>] 0) (𝓝 (S₂ A)))
    (loc : Tendsto (fun A => S₂ A/A) (𝓝[>] 0) (𝓝 σ)) :
    σ ≤ q := by
  by_contra! hn
  obtain ⟨c,lt,gt⟩ := exists_between hn
  obtain ⟨A,ha,hl,hg⟩ := ((h c lt).and (lim.and (loc.eventually (lt_mem_nhds gt)))).exists
  exact hg.not_ge (le_of_tendsto (hl.div_const A) (ha.mono fun _ he => he.le))

end
end FromAxioms.CutEntropy
