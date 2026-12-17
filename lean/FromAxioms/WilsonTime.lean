import Mathlib

/-!
# Real-time tests for low energies

A real translation correlation determines the entire spectral measure
when nonzero momenta have positive energy. For pure time translations
the mean loss of correlation by time T controls all mass above 2/T.
Conversely a state supported at low energy must stay close to its
initial value. These statements use finite positive spectral measures.
-/

set_option autoImplicit false

namespace FromAxioms.WilsonTime
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

section
/-- Correlation loss averaged over a unit interval of rescaled time. -/
def dropAt (z : ℝ) := ∫ s in Ioc (0:ℝ) 1, 1 - Real.cos (z*s)

theorem large {z : ℝ} (hz : 2 ≤ z) : 1/2 ≤ dropAt z := by
  have p : 0 < z := by linarith
  have hi : Integrable (fun s => Real.cos (z*s)) (volume.restrict (Ioc (0:ℝ) 1)) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  rw [dropAt, integral_sub (integrable_const _) hi, setIntegral_const, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.cos p.ne', integral_cos]
  have q : z⁻¹ * Real.sin z ≤ 1/2 := by
    rw [inv_mul_le_iff₀ p]
    linarith only [Real.sin_le_one z,hz]
  simpa using (show 1/2 ≤ 1 - z⁻¹ * Real.sin z by linarith only [q])

theorem bounded (z : ℝ) : 0 ≤ 1 - Real.cos z ∧ ‖1 - Real.cos z‖ ≤ 2 := by
  have h := sub_nonneg.mpr (Real.cos_le_one z)
  refine ⟨h,?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  linarith only [Real.neg_one_le_cos z]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {E : X → ℝ}

/-- At elapsed time T, the mean loss controls the mass above any
energy u with uT ≥ 2. No upper spectral cutoff is needed. -/
theorem high (he : Measurable E) {u T : ℝ} (ht : 0 ≤ T) (hu : 2 ≤ u*T) :
    μ.real (E ⁻¹' Ioi u) / 2 ≤
      ∫ s in Ioc (0:ℝ) 1, ∫ p, 1 - Real.cos (E p * (T*s)) ∂μ := by
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  let f (p : X) (s : ℝ) := 1 - Real.cos (E p * (T*s))
  have hi : Integrable (Function.uncurry f) (μ.prod τ) := by
    change Integrable (fun q : X × ℝ => 1 - Real.cos (E q.1 * (T*q.2))) _
    exact Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ => (bounded _).2)
  let S := E ⁻¹' Ioi u
  calc
    μ.real S / 2 = ∫ _ in S, (1/2:ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ p in S, ∫ s, f p s ∂τ ∂μ := by
      apply integral_mono_ae (integrable_const _) hi.integral_prod_left.integrableOn
      filter_upwards [ae_restrict_mem (he measurableSet_Ioi)] with p hp
      have h : u < E p := hp
      simpa only [Function.uncurry, dropAt, mul_assoc, f, τ] using
        large (hu.trans (mul_le_mul_of_nonneg_right h.le ht))
    _ ≤ ∫ p, ∫ s, f p s ∂τ ∂μ :=
      setIntegral_le_integral hi.integral_prod_left
        (ae_of_all _ fun p => integral_nonneg fun _ => (bounded _).1)
    _ = _ := integral_integral_swap hi

end

abbrev Momentum := EuclideanSpace ℝ (Fin 4)
def energy (p : Momentum) := p (Fin.last 3)

theorem reflect (μ : Measure Momentum) [IsFiniteMeasure μ] (z : Momentum) :
    charFun (μ + μ.map Neg.neg) z = charFun μ z + starRingEnd ℂ (charFun μ z) := by
  have hi (ν : Measure Momentum) [IsFiniteMeasure ν] :
      Integrable (fun p => Complex.exp ((⟪p,z⟫_ℝ : ℂ) * Complex.I)) ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all ν fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← charFun_neg, charFun_apply, integral_add_measure (hi μ) (hi _),
    integral_map (by fun_prop) (hi _).aestronglyMeasurable]
  simp only [charFun, inner_neg_right, inner_neg_left]

/-- At positive energies the cosine transform determines the full measure.
For a zero-energy atom we use that reflection fixes the origin. -/
theorem cosine_unique {μ ν : Measure Momentum} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ∀ᵐ p ∂μ, 0 < energy p ∨ p = 0) (b : ∀ᵐ p ∂ν, 0 < energy p ∨ p = 0)
    (h : ∀ z, (charFun μ z).re = (charFun ν z).re) : μ = ν := by
  have eq : μ + μ.map Neg.neg = ν + ν.map Neg.neg := by
    apply Measure.ext_of_charFun
    funext z
    rw [reflect,reflect]
    apply Complex.ext <;> simp [h]
  have only (m : Measure Momentum) [IsFiniteMeasure m] (w : ∀ᵐ p ∂m, 0 < energy p ∨ p = 0)
      (s : Set Momentum) (hs : MeasurableSet s) :
      (m + m.map Neg.neg) (s ∩ energy ⁻¹' Ioi 0) = m (s \ {0}) := by
    have hm : MeasurableSet (s ∩ energy ⁻¹' Ioi 0) := hs.inter (measurableSet_Ioi.preimage (show Measurable energy by unfold energy; fun_prop))
    rw [Measure.add_apply, Measure.map_apply (by fun_prop) hm]
    have zero : m (Neg.neg ⁻¹' (s ∩ energy ⁻¹' Ioi 0)) = 0 := by
      have a : ∀ᵐ p ∂m, p ∉ Neg.neg ⁻¹' (s ∩ energy ⁻¹' Ioi 0) := by
        filter_upwards [w] with p hp k
        have c : 0 < -energy p := k.2
        rcases hp with g|rfl
        · linarith
        simp [energy] at c
      simpa only [not_not, ofPred_mem_eq] using ae_iff.mp a
    rw [zero,add_zero]
    apply measure_congr
    filter_upwards [w] with p hp
    change (p ∈ s ∩ energy ⁻¹' Ioi 0) = (p ∈ s \ {0})
    rcases hp with g|rfl
    · have ne : p ≠ 0 := by intro t; simp [t,energy] at g
      simp [ne,g]
    simp [energy]
  have origin (m : Measure Momentum) :
      (m + m.map Neg.neg) {0} = m {0} + m {0} := by
    rw [Measure.add_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    simp
  have mass : μ {0} = ν {0} := by
    have e := (origin μ).symm.trans (by rw [eq,origin])
    have d := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at d
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    linarith only [d]
  ext s hs
  have sub := (only μ a s hs).symm.trans (by rw [eq,only ν b s hs])
  by_cases m : (0:Momentum) ∈ s
  · have e : s ∩ {(0:Momentum)} = {0} := inter_eq_self_of_subset_right (singleton_subset_iff.mpr m)
    rw [← measure_sdiff_add_inter (μ := μ) s (measurableSet_singleton (0:Momentum)),
      ← measure_sdiff_add_inter (μ := ν) s (measurableSet_singleton (0:Momentum)), e,sub,mass]
  simpa [Set.sdiff_singleton_eq_self m] using sub

def along (t : ℝ) : Momentum := EuclideanSpace.single (Fin.last 3) t

def loss (μ : Measure Momentum) (t : ℝ) : ℝ :=
  μ.real univ - (charFun μ (along t)).re

theorem loss_formula (μ : Measure Momentum) [IsFiniteMeasure μ] (t : ℝ) :
    loss μ t = ∫ p, 1 - Real.cos (energy p * t) ∂μ := by
  have hi : Integrable (fun p => Complex.exp ((⟪p,along t⟫_ℝ : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hi
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re, along,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial] at h
  have c : Integrable (fun p => Real.cos (energy p * t)) μ :=
    Integrable.of_bound (by unfold energy; fun_prop) 1 (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const _) c, integral_const, smul_eq_mul, mul_one]
  unfold loss charFun along energy
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
  rw [← h]
  simp only [mul_comm t]

theorem fast {μ : Measure Momentum} [IsFiniteMeasure μ] (hm : 0 < μ.real univ) {u T : ℝ}
    (ht : 0 < T) (hu : 2 ≤ u*T)
    (ha : μ.real univ/2 ≤ μ.real (energy ⁻¹' Ioi u)) :
    ∃ t ∈ Ioc (0:ℝ) T, μ.real univ / 8 < loss μ t := by
  have b := high (μ := μ) (E := energy) (by unfold energy; fun_prop) ht.le hu
  by_contra! small
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  let f := fun s : ℝ => ∫ p, 1 - Real.cos (energy p * (T*s)) ∂μ
  have k : ∀ᵐ s ∂τ, f s ≤ μ.real univ / 8 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [show f s = loss μ (T*s) from (loss_formula ..).symm]
    exact small _ ⟨mul_pos ht hs.1,mul_le_of_le_one_right ht.le hs.2⟩
  have z : (∫ s, f s ∂τ) ≤ μ.real univ / 8 := by
    by_cases i : Integrable f τ
    · simpa [τ] using integral_mono_ae i (integrable_const _) k
    rw [integral_undef i]
    positivity
  change μ.real (energy ⁻¹' Ioi u) / 2 ≤ ∫ s, f s ∂τ at b
  linarith only [b,z,ha,hm]

theorem slow {μ : Measure Momentum} [IsFiniteMeasure μ] {u t : ℝ}
    (hs : ∀ᵐ p ∂μ, energy p ∈ Ioc 0 u) (ht : 0 ≤ t) (hu : u*t ≤ 1/4) :
    loss μ t ≤ μ.real univ / 32 := by
  have c : Integrable (fun p => 1 - Real.cos (energy p * t)) μ :=
    Integrable.of_bound (by unfold energy; fun_prop) 2 (ae_of_all _ fun _ => (bounded _).2)
  have h : ∀ᵐ p ∂μ, 1 - Real.cos (energy p * t) ≤ 1/32 := by
    filter_upwards [hs] with p hp
    have a := pow_le_pow_left₀ (mul_nonneg hp.1.le ht)
      ((mul_le_mul_of_nonneg_right hp.2 ht).trans hu) 2
    linarith only [a,Real.one_sub_sq_div_two_le_cos (x := energy p * t)]
  rw [loss_formula]
  exact (integral_mono_ae c (integrable_const _) h).trans_eq (by rw [integral_const,smul_eq_mul]; ring)

end
end FromAxioms.WilsonTime
