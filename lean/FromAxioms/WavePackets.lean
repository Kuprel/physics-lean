import FromAxioms.Schrodinger3

/-!
# Continuous superpositions on the three-dimensional mass shell

The measure may be Lebesgue measure in momentum space, counting measure
on a finite family or any spectral measure. A second absolute moment
suffices for the free equation. The fourth moment controls the error
for the rest-phase-removed relativistic wave.
-/
namespace FromAxioms.WavePackets
open Schrodinger3 QuantumField MeasureTheory Filter Complex
open scoped RealInnerProductSpace Topology
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {c : α → ℂ} {p : α → Space} {ω : α → ℝ}

def packet (μ : Measure α) (c : α → ℂ) (p : α → Space) (ω : α → ℝ)
    (t : ℝ) (x : Space) : ℂ := ∫ a, c a * plane (p a) (ω a) t x ∂μ

structure Data (μ : Measure α) (c : α → ℂ) (p : α → Space) : Prop where
  measurable : Measurable p
  amplitude : Integrable c μ
  moment : Integrable (fun a => ‖c a‖ * ‖p a‖^2) μ

theorem phased (hc : Integrable c μ) {θ : α → ℝ} (hθ : Measurable θ) :
    Integrable (fun a => c a * phase (θ a)) μ := by
  refine hc.norm.mono' (hc.1.mul (Measurable.aestronglyMeasurable ?_)) ?_
  · unfold phase
    fun_prop
  · exact Eventually.of_forall fun a => by simp [norm_phase]

/-- Dominated differentiation, with a bound independent of the line parameter. -/
theorem differentiate {θ : ℝ → α → ℝ} {v : α → ℝ}
    (hc : Integrable c μ) (hm : ∀ u, Measurable (θ u))
    (hv : Integrable (fun a => c a * ((v a : ℂ) * I)) μ)
    (hd : ∀ a u, HasDerivAt (fun s => θ s a) (v a) u) (t : ℝ) :
    HasDerivAt (fun s => ∫ a, c a * phase (θ s a) ∂μ)
      (∫ a, c a * ((v a : ℂ) * I) * phase (θ t a) ∂μ) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s a => c a * phase (θ s a))
    (F' := fun s a => c a * ((v a : ℂ) * I) * phase (θ s a))
    (s := Set.univ) (x₀ := t) univ_mem
    (Eventually.of_forall fun s => (phased hc (hm s)).1)
    (phased hc (hm t)) (phased hv (hm t)).1
    (Eventually.of_forall fun a s _ => by rw [norm_mul _ (phase _), norm_phase,mul_one])
    hv.norm (Eventually.of_forall fun a s _ => by
      simpa only [mul_assoc] using (phase_derivative (hd a s)).const_mul (c a))
  exact h.2

theorem integrable_factor (hc : Integrable c μ) {f : α → ℝ} (hf : Measurable f)
    (hi : Integrable (fun a => ‖c a‖ * |f a|) μ) :
    Integrable (fun a => c a * ((f a : ℂ) * I)) μ := by
  refine hi.mono' (hc.1.mul (Measurable.aestronglyMeasurable ?_)) ?_
  · fun_prop
  · exact Eventually.of_forall fun a => by simp

variable (d : Data μ c p)
include d

theorem time (hw : Measurable ω) (hi : Integrable (fun a => ‖c a‖ * |ω a|) μ)
    (x : Space) (t : ℝ) :
    I * deriv (fun s => packet μ c p ω s x) t =
      ∫ a, c a * (ω a : ℂ) * plane (p a) (ω a) t x ∂μ := by
  have hp := d.measurable
  have h := differentiate (θ := fun s a => ⟪p a,x⟫ - ω a*s) (v := fun a => -ω a)
    d.amplitude (by intro s; fun_prop)
    (integrable_factor d.amplitude hw.neg (by simpa using hi))
    (fun a s => by simpa using (((hasDerivAt_id' s).const_mul (ω a)).const_sub ⟪p a,x⟫)) t
  unfold packet plane
  rw [h.deriv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  push_cast
  linear_combination -(c a * ω a * phase (⟪p a,x⟫ - ω a*t)) * I_mul_I

theorem component (j : Fin 3) :
    Integrable (fun a => ‖c a‖ * |p a j|) μ ∧
    Integrable (fun a => ‖c a‖ * |p a j| * |p a j|) μ := by
  have hp := d.measurable
  have hm : Measurable (fun a => |p a j|) := by fun_prop
  have h (a) : |p a j|^2 ≤ ‖p a‖^2 := by
    rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => (p a i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  constructor
  · refine (d.amplitude.norm.add d.moment).mono' (d.amplitude.norm.1.mul
      hm.aestronglyMeasurable) ?_
    filter_upwards with a
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_norm,abs_abs]
    nlinarith [mul_le_mul_of_nonneg_left (show |p a j| ≤ 1 + ‖p a‖^2 by
      nlinarith [h a,sq_nonneg (|p a j| - 1)]) (norm_nonneg (c a))]
  · refine d.moment.mono' ((d.amplitude.norm.1.mul hm.aestronglyMeasurable).mul
      hm.aestronglyMeasurable) ?_
    filter_upwards with a
    simp only [Real.norm_eq_abs,abs_mul,abs_norm,abs_pow,abs_abs,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)

theorem space_second (hw : Measurable ω) (x : Space) (t : ℝ) (j : Fin 3) :
    second (fun s : ℝ => packet μ c p ω t (x + s • axis j)) 0 =
      ∫ a, -(c a * (p a j : ℂ)^2 * plane (p a) (ω a) t x) ∂μ := by
  have hp := d.measurable
  let θ := fun (s : ℝ) a => ⟪p a,x + s • axis j⟫ - ω a*t
  have hm (s) : Measurable (θ s) := by unfold θ; fun_prop
  have hv : Measurable (fun a => p a j) := by fun_prop
  have hd (a) := line_derivative (p a) x (ω a) t j
  obtain ⟨h₁,h₂⟩ := component d j
  have h' := integrable_factor d.amplitude hv h₁
  have h'' := integrable_factor h' hv (by simpa using h₂)
  unfold second packet plane
  rw [show deriv (fun s => ∫ a, c a * phase (θ s a) ∂μ) = _ from
    funext fun s => (differentiate d.amplitude hm h' hd s).deriv,
    (differentiate h' hm h'' hd 0).deriv]
  apply integral_congr_ae
  filter_upwards with a
  simp only [θ,zero_smul,add_zero]
  linear_combination (c a * (p a j : ℂ)^2 * phase (⟪p a,x⟫ - ω a*t)) * I_mul_I

theorem operator (hw : Measurable ω) (m t : ℝ) (x : Space) :
    free m (packet μ c p ω t) x =
      ∫ a, c a * (quadratic m (p a) : ℂ) * plane (p a) (ω a) t x ∂μ := by
  have hp := d.measurable
  have hi (j : Fin 3) : Integrable
      (fun a => -(c a * (p a j : ℂ)^2 * plane (p a) (ω a) t x)) μ := by
    apply Integrable.neg
    refine phased ?_ (by fun_prop)
    refine (component d j).2.mono' (d.amplitude.1.mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards with a
    simp [pow_two,mul_assoc]
  unfold free laplacian
  simp only [space_second d hw]
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_neg,← integral_div]
  apply integral_congr_ae
  filter_upwards with a
  simp only [Finset.sum_neg_distrib,neg_neg,← Finset.sum_mul,← Finset.mul_sum,← norm_square]
  unfold quadratic
  push_cast
  ring

theorem quadratic_integrable (m : ℝ) :
    Integrable (fun a => ‖c a‖ * |quadratic m (p a)|) μ := by
  simpa only [quadratic,abs_div,abs_pow,abs_norm,← mul_div_assoc] using
    d.moment.div_const |2*m|

/-- Exact evolution at the quadratic dispersion, for arbitrary spectral measure. -/
theorem free_equation (m t : ℝ) (x : Space) :
    let ψ := packet μ c p (fun a => quadratic m (p a))
    I * deriv (fun s => ψ s x) t = free m (ψ t) x := by
  have hp := d.measurable
  have hw : Measurable (fun a => quadratic m (p a)) := by unfold quadratic; fun_prop
  exact (time d hw (quadratic_integrable d m) x t).trans (operator d hw m t x).symm

theorem weighted_integrable (hw : Measurable ω) {f : α → ℝ} (hf : Measurable f)
    (hi : Integrable (fun a => ‖c a‖ * |f a|) μ) (t : ℝ) (x : Space) :
    Integrable (fun a => c a * (f a : ℂ) * plane (p a) (ω a) t x) μ := by
  have hp := d.measurable
  refine phased ?_ (by fun_prop)
  refine hi.mono' (d.amplitude.1.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_
  exact Eventually.of_forall fun _ => by simp

theorem slow_integrable (m : ℝ) (hm : 0 < m) :
    Integrable (fun a => ‖c a‖ * |slow m (p a)|) μ := by
  have hp := d.measurable
  refine (quadratic_integrable d m).mono' (d.amplitude.norm.1.mul
    (Measurable.aestronglyMeasurable (by unfold slow kinetic; fun_prop))) ?_
  filter_upwards with a
  have hl : 0 ≤ slow m (p a) := sub_nonneg.mpr
    ((Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)))
  have hq : slow m (p a) ≤ quadratic m (p a) :=
    sub_nonneg.mp ((kinetic_correction _ _ hm).symm ▸
      (show 0 ≤ kinetic m ‖p a‖ ^ 2 / (2*m) by positivity))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)),
    abs_of_nonneg hl,abs_of_nonneg (hl.trans hq)]
  exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)

omit d in
theorem rest_packet (m t : ℝ) (x : Space) :
    phase (m*t) * packet μ c p (fun a => energy m (p a)) t x =
      packet μ c p (fun a => slow m (p a)) t x := by
  unfold packet
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun a => by
    dsimp only; rw [mul_left_comm,remove_rest])

/-- A global residual bound for the actual relativistic superposition. -/
theorem relativistic (m : ℝ) (hm : 0 < m)
    (h4 : Integrable (fun a => ‖c a‖ * ‖p a‖^4) μ) (t : ℝ) (x : Space) :
    ‖residual m (fun s y => phase (m*s) *
      packet μ c p (fun a => energy m (p a)) s y) t x‖ ≤
      (∫ a, ‖c a‖ * ‖p a‖^4 ∂μ) / (8*m^3) := by
  have hp := d.measurable
  have hw : Measurable (fun a => slow m (p a)) := by unfold slow kinetic; fun_prop
  have hq : Measurable (fun a => quadratic m (p a)) := by unfold quadratic; fun_prop
  have h₁ := weighted_integrable d hw hw (slow_integrable d m hm) t x
  have h₂ := weighted_integrable d hw hq (quadratic_integrable d m) t x
  simp only [rest_packet]
  rw [Schrodinger3.residual,time d hw (slow_integrable d m hm),operator d hw,
    ← integral_sub h₁ h₂,← integral_div]
  apply norm_integral_le_of_norm_le (h4.div_const _)
  filter_upwards with a
  rw [← sub_mul,← mul_sub,← ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,show ‖plane (p a) (slow m (p a)) t x‖ = 1 from norm_phase _,
    mul_one,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (error _ hm _) (norm_nonneg _)

omit d in
theorem continuous_packet (f : Space → ℂ) (h : Integrable f)
    (h₂ : Integrable (fun k => ‖f k‖ * ‖k‖^2)) (m t : ℝ) (x : Space) :
    let ψ := packet volume f id (quadratic m)
    I * deriv (fun s => ψ s x) t = free m (ψ t) x :=
  free_equation (p := id) ⟨measurable_id,h,h₂⟩ m t x

omit d in
theorem finite_packet {ι : Type*} [Fintype ι] (f : ι → ℂ) (k : ι → Space)
    (m : ℝ) (hm : 0 < m) (t : ℝ) (x : Space) :
    ‖residual m (fun s y => ∑ i, f i * phase (m*s) * plane (k i) (energy m (k i)) s y) t x‖ ≤
      ∑ i, ‖f i‖ * (‖k i‖^4 / (8*m^3)) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have D : Data Measure.count f k := ⟨measurable_of_finite _,by simp,by simp⟩
  simpa only [packet,integral_count,Finset.mul_sum,Finset.sum_div,mul_div_assoc,
    mul_assoc,mul_left_comm,mul_comm] using relativistic D m hm (by simp) t x

end
end FromAxioms.WavePackets
