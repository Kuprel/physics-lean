import math.MixtureIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# One real smooth test separating countably many pairs of profiles

Given a common point where each pair differs as a germ, any neighborhood
contains a compactly supported test whose integrals distinguish all pairs.
This holds even if some or all of the pairs agree at the common point.
-/
namespace Theory.SmoothMixture
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]
    {a b : X → ℂ} {p : X} {r : ℝ}

theorem test_at (ha : Continuous a) (hb : Continuous b)
    (e : ¬ a =ᶠ[𝓝 p] b) (hr : 0 < r) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ ball p r ∧
      (∫ x, g x • a x) ≠ ∫ x, g x • b x := by
  by_contra! h
  have c := ha.sub hb
  have k : ∀ᵐ x ∂volume, x ∈ ball p r → (a-b) x = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (c.locallyIntegrable.locallyIntegrableOn _) ?_
    intro g hg hk hgk
    have i {u : X → ℂ} (hu : Continuous u) : Integrable (fun x => g x • u x) :=
      (hg.continuous.smul hu).integrable_of_hasCompactSupport hk.smul_right
    simp only [Pi.sub_apply, smul_sub, integral_sub (i ha) (i hb), h g hg hk hgk, sub_self]
  have he : EqOn (a-b) 0 (ball p r) := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' measurableSet_ball).mpr k) isOpen_ball c.continuousOn continuousOn_const
  exact e (eventually_of_mem (ball_mem_nhds p hr) fun x hx => sub_eq_zero.mp (he hx))

theorem normalized_test (ha : Continuous a) (hb : Continuous b)
    (e : ¬ a =ᶠ[𝓝 p] b) (hr : 0 < r) (n : ℕ) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, x ∉ closedBall p r → g x = 0) ∧
      (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ 1) ∧
      (∫ x, g x • a x) ≠ ∫ x, g x • b x := by
  obtain ⟨g,hg,hk,hs,hd⟩ := test_at ha hb e hr
  obtain ⟨u,hu,hm⟩ := normalize hg hk n
  refine ⟨u • g,hg.const_smul u,?_,hm,?_⟩
  · intro x hx
    have e : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (ball_subset_closedBall (hs h))
    simp [e]
  · simp only [Pi.smul_apply, smul_assoc, integral_smul]
    exact fun h => hd (smul_right_injective ℂ hu.ne' h)

theorem common_test {ι : Type*} [Nonempty ι] [Countable ι] {u v : ι → X → ℂ}
    (ha : ∀ i, Continuous (u i)) (hb : ∀ i, Continuous (v i))
    (e : ∀ i, ¬ u i =ᶠ[𝓝 p] v i) {S : Set X} (hs : S ∈ 𝓝 p) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ S ∧
      ∀ i, (∫ x, g x • u i x) ≠ ∫ x, g x • v i x := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hk := isCompact_closedBall p r
  obtain ⟨j,hj⟩ := exists_surjective_nat ι
  choose w hw h0 h1 hn using fun n => normalized_test (ha (j n)) (hb (j n)) (e (j n)) hr n
  let F : Family (closedBall p r) := ⟨w,hw,h0,h1⟩
  have d (i : ι) : F.curve (u i) ≠ F.curve (v i) := by
    obtain ⟨n,rfl⟩ := hj i
    apply AnalyticSelection.ne_of_coeff (F.expansion hk (ha _)) (F.expansion hk (hb _)) (i := n)
    rw [Family.coefficient, Family.coefficient, Ne, div_left_inj' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℂ) ≠ 0)]
    exact hn n
  obtain ⟨t,_,ht⟩ := AnalyticSelection.common
    (fun i => AnalyticSelection.all_of_series (F.expansion hk (ha i)))
    (fun i => AnalyticSelection.all_of_series (F.expansion hk (hb i))) d zero_lt_one
  refine ⟨F.mix t,F.smooth_mix t,F.compact hk t,(F.support hk.isClosed t).trans sub,fun i => ?_⟩
  rw [← F.at_real, ← F.at_real]
  exact ht i

end
end Theory.SmoothMixture
