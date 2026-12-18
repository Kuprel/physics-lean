import math.MetricReadings
import physics.Axioms
import physics.FieldCalibration
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Axioms ExperimentalConditions WeakField VariationalResponse Forces Matrix Filter Topology Set

open MetricReadings

theorem MetricReadings.calibration_of_meter {D : Device} {p : Tests}
    (h : ∃ meter : ℝ → ℝ, Function.Injective meter ∧
    ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      p false (L,k,h,t) (i,j) = meter (push L (change D k h t) i j) ∧
      p true (L,k,h,t) (i,j) = meter (change D (L *ᵥ k) (push L h) t i j)) :
    ∃ decode, E133 D p decode ∧ E134 D p decode := by
  obtain ⟨meter,inj,read⟩ := h
  obtain ⟨decode,left⟩ := inj.hasLeftInverse
  refine ⟨decode,?_,?_⟩
  · intro L hl k h
    filter_upwards [read L hl k h] with t r i j
    rw [(r i j).1,left _]
  · intro L hl k h
    filter_upwards [read L hl k h] with t r i j
    rw [(r i j).2,left _]

namespace MetricReadings

variable {D : Device} {p : Tests} {K : Symbol}

theorem measured (test : MetricExperiment D p) : Measured D (response D) :=
  measured_of_drive (all_drives test.smooth test.drive)

/-- Agreement on the directional readings fixes the whole symbol. -/
theorem identifies (test : MetricExperiment D p) (m : Measured D K) : K = response D :=
  m.unique (measured test)

theorem four_derivatives (test : MetricExperiment D p) : ContDiffAt ℝ 4 (response D) 0 :=
  response_smooth test.smooth

theorem frame_law (same : A22 p) (test : MetricExperiment D p) : Covariant (response D) := by
  obtain ⟨decode,base,rotated⟩ := test.calibrated
  apply (measured test).covariant
  intro L hl k h
  filter_upwards [base L hl k h,rotated L hl k h] with t h₀ h₁
  funext i j
  rw [← h₁ i j,← h₀ i j,same true false]

theorem regular_metric_response (same : A22 p) (test : MetricExperiment D p) :
    Regular (response D) := by
  refine ⟨four_derivatives test,frame_law same test,?_,?_⟩
  · intro k h hh i j
    exact sub_eq_zero.mp (vanishes (measured test) (skew i j) (test.order k h hh i j))
  · intro k h hh j
    exact vanishes (measured test) (flux k j) (test.balance k h hh j)

/-- The result applies to any proposed symbol giving all the same readings. -/
theorem regular_of_measured (same : A22 p) (test : MetricExperiment D p) (m : Measured D K) :
    Regular K :=
  (identifies test m).symm ▸ regular_metric_response same test

theorem low_energy (same : A22 p) (test : MetricExperiment D p) :
    let K := response D
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - leading K k h‖ ≤ (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ :=
  (regular_metric_response same test).low_energy

/-- The smooth identity contact term fails these physical tests. -/
theorem excludes_contact (same : A22 p) (test : MetricExperiment D p) :
    ¬ Measured D (fun _ => ContinuousLinearMap.id ℝ Field) :=
  fun m => FieldCalibration.contact.2 (regular_of_measured same test m)

namespace Example

set_option maxHeartbeats 600000 in
theorem tests : A22 readings ∧ MetricExperiment device readings := by
  refine ⟨fun _ _ _ _ => rfl,?_,smooth.contDiffAt,?_,?_,?_⟩
  · intro k _
    have hd : DifferentiableAt ℝ (fun h : Field => (k,h)) 0 := by fun_prop
    have ds := smooth.differentiable (by norm_num) (k,0)
    change DifferentiableAt ℝ (Function.uncurry device ∘ fun h => (k,h)) 0
    exact ds.comp 0 hd
  · apply calibration_of_meter
    refine ⟨meter,?_,?_⟩
    · intro x y e
      unfold meter at e
      exact Real.arctan_injective ((div_left_inj' Real.pi_pos.ne').mp (add_right_cancel e))
    · intro L hl k h
      filter_upwards with t i j
      refine ⟨rfl,?_⟩
      have eq : change device (L *ᵥ k) (push L h) t = push L (change device k h t) := by
        rw [change,change,map_sub,← map_smul,device_frame hl]
        have base := device_frame hl k 0
        rw [map_zero] at base
        rw [base]
      rw [eq]
      rfl
  · intro k h hh i j
    apply small
    exact sub_eq_zero.mpr (Reciprocity.candidate_symm 1 (-1) 0 (-0) 1 k hh i j)
  · intro k h hh j
    exact small k h _ ((conserved_iff 1 (-1) 0 (-0) 1).mpr ⟨rfl,rfl,rfl⟩ k h hh j)

/-- The shear signal survives at first order. A distinct trace probe
has a nonzero imbalance at every nonzero drive, of precisely order two. -/
theorem finite_imbalance :
    Regular (response device) ∧ response device spatial tH12 1 2 = 1 ∧
    ∀ t : ℝ, divergence time (change device time eta t) 0 = 4 * t^2 := by
  refine ⟨regular_metric_response tests.1 tests.2,?_,?_⟩
  · have he : family 1 0 spatial tH12 = tH12 := by
      simpa [profile] using Examples.shear (fun _ => 1) 1
    rw [recovered,he]
    rfl
  · exact trace_imbalance
end Example
end MetricReadings
end
end Theory
