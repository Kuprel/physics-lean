import math.SparseDamping
import math.EuclideanGap
import math.PressureMass

/-!
# A spectral gap from sparse correlation readings

The times may depend on the vector. There is neither a common sampling
schedule nor a uniform prefactor. The input concerns a dense family in
the vacuum complement, so the conclusion excludes continuous spectrum.
-/

namespace Theory.EuclideanDecay
noncomputable section
open Filter Topology Set Real StoneCayley PressureSlope
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : E →ₗ.[ℂ] E} (S : Heat H) {Ω : E} {D : Set E} {Δ r : ℝ}

theorem corr_nonnegative (v : E) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ corr S v x := by
  rw [← add_halves x,midpoint S v _ (div_nonneg hx (show (0:ℝ) ≤ 2 by norm_num))]
  exact sq_nonneg _

theorem midpoint_product (v : E) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    corr S v (x+y)^2 ≤ corr S v x * corr S v (x+y+y) := by
  have a := div_nonneg hx (show (0:ℝ) ≤ 2 by norm_num)
  have b := add_nonneg a hy
  have e : corr S v (x+y) = (⟪S.T (x/2) v,S.T (x/2+y) v⟫_ℂ).re := by
    rw [corr,S.symmetry _ a,← S.add _ _ a b,show x/2+(x/2+y) = x+y by ring]
  have d := midpoint S v _ a
  have g := midpoint S v _ b
  rw [add_halves] at d
  rw [show x/2+y+(x/2+y) = x+y+y by ring] at g
  rw [e,d,g,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) _

/-- Continuity at the endpoint follows on the operator domain. -/
theorem corr_regular {v : E} (hv : v ∈ H.domain) :
    ContinuousWithinAt (corr S v) (Ici 0) 0 :=
  by
    have a : ContinuousWithinAt (fun _ : ℝ => v) (Ici 0) 0 := continuousWithinAt_const
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (a.inner (𝕜 := ℂ) (S.velocity ⟨v,hv⟩).continuousWithinAt)

theorem sampled (hd : ∀ v ∈ D, ContinuousWithinAt (corr S v) (Ici 0) 0)
    (hb : ∀ v ∈ D, ∃ C, ∃ᶠ t in atTop, corr S v t ≤ C * exp (-Δ*t)) :
    decays S D Δ := by
  intro v hv
  obtain ⟨C,b⟩ := hb v hv
  exact ⟨_,SparseDamping.decay (corr_nonnegative S v) (midpoint_product S v) (hd v hv) b⟩

variable [CompleteSpace E]

theorem sampled_gap (h : IsSelfAdjoint H) (unit : ‖Ω‖ = 1) (vac : (Ω,0) ∈ H.graph)
    (hd : denseAway Ω D) (dom : ∀ v ∈ D, v ∈ H.domain)
    (hb : ∀ v ∈ D, ∃ C, ∃ᶠ t in atTop, corr S v t ≤ C * exp (-Δ*t))
    (hr : r ∈ Ioo 0 Δ) : (r:ℂ) ∉ EuclideanGap.spectrum H :=
  EuclideanGap.gap S h unit vac hd
    (sampled S (fun v hv => corr_regular S (dom v hv)) hb) hr

/-- The thermal criterion needs the mean only at arbitrarily late times.
The weights can come from a different spectral distribution for each
probe. The supporting-line hypothesis also allows continuous spectra. -/
theorem energy_gap (h : IsSelfAdjoint H) (unit : ‖Ω‖ = 1) (vac : (Ω,0) ∈ H.graph)
    (hd : denseAway Ω D)
    (hb : ∀ v ∈ D, v ≠ 0 → ∃ p e : ℝ → ℝ, (∀ t, 0 < t → corr S v t = exp (p t)) ∧
      Energy p e ∧ ∃ᶠ t in atTop, Δ ≤ e t)
    (hr : r ∈ Ioo 0 Δ) : (r:ℂ) ∉ EuclideanGap.spectrum H := by
  apply EuclideanGap.gap S h unit vac hd _ hr
  intro v hv
  by_cases z : v = 0
  · exact ⟨0,fun _ _ => by simp [z,corr]⟩
  obtain ⟨p,e,eq,u,b⟩ := hb v hv z
  have lo (x : ℝ) (hx : 0 < x) : Δ ≤ e x := by
    obtain ⟨t,ht,xt⟩ := (b.and_eventually (eventually_ge_atTop x)).exists
    exact ht.trans (u.antitone hx (hx.trans_le xt) xt)
  have bound : ∀ᶠ t in atTop, corr S v t ≤ exp (p 1 + Δ) * exp (-Δ*t) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [eq _ (zero_lt_one.trans_le ht),← exp_add,exp_le_exp]
    linarith [u.upper lo zero_lt_one ht]
  exact ⟨_,sharpen_tail _ (sq_nonneg _) _ (cs S v) _ _ bound⟩

end
end Theory.EuclideanDecay
