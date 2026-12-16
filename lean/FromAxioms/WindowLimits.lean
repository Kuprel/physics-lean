import FromAxioms.WindowBoost

/-!
# Spectral integrals from increasing experimental coverage

A scan consists of finite windows below the desired weight. The windows
need only approach it pointwise. Their readings first give integrability
by Fatou's lemma and then recover the integral by dominated convergence.
-/
namespace FromAxioms.WindowLimits
open MeasureTheory Filter Topology LorentzSpectrum SpectralBoost ObserverSpectrum WindowBoost
noncomputable section

def scan (f : Four → ℝ) (g : ℕ → Window) :=
  (∀ n p, 0 ≤ g n p ∧ g n p ≤ f p) ∧ ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (f p))

variable (R : Readings) {f : Four → ℝ} {g : ℕ → Window}

theorem bounded (h : scan f g) {C : ℝ} (hc : ∀ᶠ n in atTop, R (g n) ≤ C) :
    Integrable f (spectrum R) := by
  have hn : 0 ≤ᵐ[spectrum R] f := Eventually.of_forall fun p => (h.1 0 p).1.trans (h.1 0 p).2
  refine ⟨aestronglyMeasurable_of_tendsto_ae (f := fun n => ⇑(g n)) atTop
    (fun n => (g n).continuous.aestronglyMeasurable) (Eventually.of_forall h.2),
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  let u := fun n p => ENNReal.ofReal (g n p)
  have he (p : Four) : ENNReal.ofReal (f p) = liminf (fun n => u n p) atTop :=
    (ENNReal.tendsto_ofReal (h.2 p)).liminf_eq.symm
  simp_rw [he]
  apply lt_of_le_of_lt (lintegral_liminf_le (f := u) (fun n => by unfold u; fun_prop))
  apply lt_of_le_of_lt (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hc] with n hn
  unfold u
  rw [← ofReal_integral_eq_lintegral_ofReal (f := ⇑(g n))
    ((g n).continuous.integrable_of_hasCompactSupport (g n).hasCompactSupport)
    (Eventually.of_forall fun p => (h.1 n p).1), read]
  exact ENNReal.ofReal_le_ofReal hn

theorem recover (h : scan f g) {y : ℝ} (hy : Tendsto (fun n => R (g n)) atTop (𝓝 y)) :
    Integrable f (spectrum R) ∧ y = ∫ p, f p ∂spectrum R := by
  have hi := bounded R h (hy.eventually (ge_mem_nhds (show y < y+1 by linarith)))
  refine ⟨hi,tendsto_nhds_unique hy ?_⟩
  simp_rw [← read]
  apply tendsto_integral_of_dominated_convergence f
    (fun n => (g n).continuous.aestronglyMeasurable) hi _ (Eventually.of_forall h.2)
  intro n
  exact Eventually.of_forall fun p => (Real.norm_of_nonneg (h.1 n p).1).trans_le (h.1 n p).2

def weight (d : ℕ) (p : Four) := ((1 + max 0 (energy p.1))^d)⁻¹

theorem growth_of_scan (lo : lower R) {d : ℕ} (h : scan (weight d) g)
    {C : ℝ} (hc : ∀ n, R (g n) ≤ C) : growth R := by
  refine ⟨d,(bounded R h (Eventually.of_forall hc)).congr ?_⟩
  filter_upwards [ObserverSpectrum.support (spectrum R) (WindowBoost.floor R lo)] with p hp
  simp only [weight,max_eq_right (show 0 ≤ energy p.1 from add_nonneg hp.1 hp.2.1)]

end
end FromAxioms.WindowLimits
