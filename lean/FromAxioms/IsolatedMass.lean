import FromAxioms.TranslationSpectrum
import FromAxioms.SpinStatistics

/-!
# Isolated mass and the pole of a connected spectral integral

The vector is a smeared scalar excitation with its vacuum part removed.
The input is the joint translation spectrum, not a mass decomposition.
Pushing that measure forward by the invariant squared mass is sufficient
for the pole calculation. The result is about finite vector measures.
-/
namespace FromAxioms.IsolatedMass
noncomputable section
open MeasureTheory Filter Topology Set SpinStatistics
open scoped InnerProductSpace
abbrev Event := Fin 4 → ℝ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def connected (Ω x : H) := x - ⟪Ω,x⟫_ℂ • Ω

theorem orthogonal {Ω : H} (h : ⟪Ω,Ω⟫_ℂ = 1) (x : H) :
    ⟪Ω,connected Ω x⟫_ℂ = 0 := by
  rw [connected,inner_sub_right,inner_smul_right,h,mul_one,sub_self]

def square (p : Event) := -interval p
theorem measurable : Measurable square := by unfold square interval; fun_prop

def masses (μ : Measure Event) := μ.map square

theorem invariant (μ : Measure Event) (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsFrameChange A) :
    masses (μ.map A.mulVec) = masses μ := by
  have hc : Continuous A.mulVec := A.mulVecLin.continuous_of_finiteDimensional
  have eq : square ∘ A.mulVec = square := by
    funext p
    simp only [Function.comp_apply,square,frame_change_keeps_interval A h]
  rw [masses,Measure.map_map measurable hc.measurable,eq]
  rfl

theorem support {μ : Measure Event} (cone : ∀ᵐ p ∂μ, interval p ≤ 0) :
    ∀ᵐ s ∂masses μ, 0 ≤ s := by
  rw [masses,ae_map_iff measurable.aemeasurable measurableSet_Ici]
  filter_upwards [cone] with p hp using neg_nonneg.mpr hp

/-- The shell overlap is produced by restriction of the joint spectral
measure. Its norm is independent of the choice of a realizing vector. -/
theorem projection [CompleteSpace H] (D : TranslationSpectrum.Data Event H) (x : H) (s : ℝ) :
    ∃ y : H, D.μ y = (D.μ x).restrict (square ⁻¹' {s}) ∧
      (masses (D.μ x)).real {s} = ‖y‖^2 := by
  obtain ⟨y,hy⟩ := D.restrict x (measurable (measurableSet_singleton s))
  refine ⟨y,hy,?_⟩
  rw [← D.mass,hy,Measure.real_def,Measure.real_def,masses,
    Measure.map_apply measurable (measurableSet_singleton s),Measure.restrict_apply_univ]

def propagator (ρ : Measure ℝ) (z : ℂ) := ∫ t : ℝ, (z - t)⁻¹ ∂ρ
def regular (ρ : Measure ℝ) (s : ℝ) := propagator (ρ.restrict {s}ᶜ)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {s δ : ℝ}

/-- A gap only on the complement of the atom. -/
def Gap (ρ : Measure ℝ) (s δ : ℝ) : Prop :=
  ∀ᵐ t ∂ρ.restrict {s}ᶜ, δ ≤ |t-s|

theorem separated {z : ℂ} {t : ℝ} (ht : δ ≤ |t-s|)
    (hz : z ∈ Metric.ball (s:ℂ) (δ/2)) : δ/2 < ‖z-t‖ := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have h := norm_sub_norm_le ((t:ℂ)-s) (z-s)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (t:ℂ) z, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith

theorem finite (hd : 0 < δ) (gap : Gap ρ s δ) {z : ℂ}
    (hz : z ∈ Metric.ball (s:ℂ) (δ/2)) :
    Integrable (fun t : ℝ => (z-t)⁻¹) (ρ.restrict {s}ᶜ) := by
  apply (integrable_const ((δ/2)⁻¹)).mono' (by fun_prop)
  filter_upwards [gap] with t ht
  rw [norm_inv]
  exact inv_anti₀ (by positivity) (separated ht hz).le


theorem expansion (hd : 0 < δ) (gap : Gap ρ s δ) {z : ℂ}
    (hz : z ∈ Metric.ball (s:ℂ) (δ/2)) :
    propagator ρ z = (ρ.real {s} : ℂ) / (z-s) + regular ρ s z := by
  have h : Integrable (fun t : ℝ => (z-t)⁻¹) ρ := by
    rw [← integrableOn_univ,← union_compl_self ({s} : Set ℝ)]
    exact (integrableOn_singleton (by finiteness)).union (finite hd gap hz)
  rw [propagator,← integral_add_compl (measurableSet_singleton s) h, integral_singleton,
    Complex.real_smul,div_eq_mul_inv]
  rfl

theorem analytic (hd : 0 < δ) (gap : Gap ρ s δ) :
    AnalyticOnNhd ℂ (regular ρ s) (Metric.ball (s:ℂ) (δ/2)) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => (w-t)⁻¹)
    (F' := fun (w : ℂ) (t : ℝ) => -1 / (w-t)^2)
    (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun _ => by fun_prop) (finite hd gap hz)
    (by apply Measurable.aestronglyMeasurable; fun_prop) (bound := fun _ => ((δ/2)^2)⁻¹) (by
      filter_upwards [gap] with t ht w hw
      rw [norm_div,norm_neg,norm_one,norm_pow,one_div]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (separated ht hw).le 2))
    (integrable_const _) (by
      filter_upwards [gap] with t ht w hw
      exact ((hasDerivAt_id' w).sub_const (t:ℂ)).inv
        (norm_pos_iff.mp ((half_pos hd).trans (separated ht hw))))
  exact h.2.differentiableAt.differentiableWithinAt

theorem residue (hd : 0 < δ) (gap : Gap ρ s δ) :
    Tendsto (fun z : ℂ => (z-s) * propagator ρ z) (𝓝[≠] (s:ℂ)) (𝓝 (ρ.real {s} : ℂ)) := by
  have hc := (analytic hd gap _ (Metric.mem_ball_self (half_pos hd))).continuousAt
  have ht : Tendsto (fun z : ℂ => (ρ.real {s} : ℂ) + (z-s) * regular ρ s z)
      (𝓝[≠] (s:ℂ)) (𝓝 (ρ.real {s} : ℂ)) := by
    have h : ContinuousAt (fun z : ℂ => (ρ.real {s} : ℂ) + (z-s) * regular ρ s z) s := by
      fun_prop
    simpa using (h.continuousWithinAt (s := {(s:ℂ)}ᶜ)).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (s:ℂ) (half_pos hd))] with z h hz
  rw [expansion hd gap hz,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr (show z ≠ (s:ℂ) from h))]

/-- A nonzero component in the isolated mass shell gives a genuine simple
pole, in the convention with denominator z minus squared mass. -/
theorem pole (D : TranslationSpectrum.Data Event H) (Ω x y : H)
    (hy : D.μ y = (D.μ (connected Ω x)).restrict (square ⁻¹' {s}))
    (hn : y ≠ 0) (hd : 0 < δ) (gap : Gap (masses (D.μ (connected Ω x))) s δ) :
    let m := masses (D.μ (connected Ω x))
    m.real {s} = ‖y‖^2 ∧ 0 < m.real {s} ∧
      AnalyticAt ℂ (regular m s) (s:ℂ) ∧
      Tendsto (fun z : ℂ => (z-s) * propagator m z) (𝓝[≠] (s:ℂ)) (𝓝 ((‖y‖:ℂ)^2)) := by
  let m := masses (D.μ (connected Ω x))
  let _ : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  have e : m.real {s} = ‖y‖^2 := by
    rw [← D.mass,hy,Measure.real_def,Measure.real_def,Measure.restrict_apply_univ]
    exact congrArg ENNReal.toReal (Measure.map_apply measurable (measurableSet_singleton s))
  refine ⟨e,e.symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hn),analytic hd gap _
    (Metric.mem_ball_self (half_pos hd)),?_⟩
  rw [← Complex.ofReal_pow, ← e]
  exact residue hd gap

end
end FromAxioms.IsolatedMass
