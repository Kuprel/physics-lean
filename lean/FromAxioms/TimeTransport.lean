import FromAxioms.TimeKernel
import FromAxioms.VectorIntegral

/-!
# Vertical transport after time integration

Holomorphy relates the derivative in depth to a real translation.
Translating the integration variable then puts the whole derivative
on the profiles. This uses no derivatives in the transverse variables.
-/
namespace FromAxioms.TimeKernel
open SectionDecay SectionTransport
open MeasureTheory Filter Topology Complex Metric
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {W : Kernel k E} {v : Times k} {y : ℝ}

def along (W : Kernel k E) (v : Times k) (F : Tests k) (z : ℂ) :=
  ∫ t, W (t+z.re • v) (-z.im) (q t F)

def down (y : ℝ) : ℂ := y * (-I)

theorem unit (v : Times k) {x : ℝ} (p : |x| ≤ 1) : ‖x • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) p

omit [CompleteSpace E] in
theorem analytic (h : Family W v) (F : Tests k) (p : 0 < y) (u : y ≤ 1) :
    DifferentiableAt ℂ (along W v F) (down y) := by
  obtain ⟨d,B,b,l⟩ := h.bound
  let S := {z : ℂ | |z.re| < 1 ∧ y/2 < -z.im ∧ -z.im < 2}
  have a : S ∈ 𝓝 (down y) := by
    have j : IsOpen S := (isOpen_lt (continuous_re.abs) continuous_const).inter
      ((isOpen_lt continuous_const continuous_im.neg).inter (isOpen_lt continuous_im.neg continuous_const))
    apply j.mem_nhds
    simp only [S,Set.mem_ofPred_eq,down,mul_neg,neg_re,mul_I_re,ofReal_im,neg_zero,
      abs_zero,neg_im,mul_I_im,ofReal_re,neg_neg]
    exact ⟨zero_lt_one,half_lt_self p,u.trans_lt one_lt_two⟩
  refine VectorIntegral.analytic_integral (F := fun z t => W (t+z.re • v) (-z.im) (q t F))
    a (fun z hz => ?_) (fun t z hz => h.analytic t _ z (neg_pos.mp ((half_pos p).trans hz.2.1)))
    (SectionDecay.integrable.mul_const (A d B ‖v‖ F / (y/2)^d)) (fun t z hz => ?_)
  · simpa only [sub_zero] using h.meas (z.re • v) 0 F _ ((half_pos p).trans hz.2.1) hz.2.2.le
  simpa only [sub_zero] using local_estimate l b t F (half_pos p) hz.2.1.le hz.2.2.le
    (unit v hz.1.le) (show ‖(0 : Times k)‖ ≤ ‖v‖ by simp)

def shifted (W : Kernel k E) (v : Times k) (F : Tests k) (y u : ℝ) (t : Times k) :=
  W t y (q (t-u • v) F)

omit [CompleteSpace E] in
theorem shift_eq (W : Kernel k E) (v : Times k) (F : Tests k) (y u : ℝ) :
    along W v F (u + down y) = ∫ t, shifted W v F y u t := by
  rw [← integral_add_right_eq_self (shifted W v F y u) (u • v)]
  simp [along,shifted,down]

def slope (W : Kernel k E) (v : Times k) (F : Tests k) (y u : ℝ) (t : Times k) :=
  ∑ i, (-v i) • shifted W v (P i F) y u t

omit [CompleteSpace E] in
theorem slope_zero (h : Family W v) (F : Tests k) (p : 0 < y) (u : y ≤ 1) :
    Integrable (slope W v F y 0) volume ∧
    (∫ t, slope W v F y 0 t) = ∑ i, (-v i) • J W (P i F) y := by
  have a (i : Fin k) (_ : i ∈ Finset.univ) :
      Integrable (fun t => (-v i) • W t y (q t (P i F))) volume :=
    (integrable h (P i F) p (u.trans one_le_two)).smul _
  unfold slope shifted J
  simp only [zero_smul,sub_zero]
  exact ⟨integrable_finsetSum _ a,by rw [integral_finsetSum _ a]; simp_rw [integral_smul]⟩

omit [CompleteSpace E] in
theorem horizontal (h : Family W v) (F : Tests k) (p : 0 < y) (u : y ≤ 1) :
    HasDerivAt (fun x : ℝ => along W v F (x + down y)) (∑ i, (-v i) • J W (P i F) y) 0 := by
  obtain ⟨d,B,b,l⟩ := h.bound
  let M (i : Fin k) (t : Times k) := ‖-v i‖ * (tail t * (A d B ‖v‖ (P i F) / y^d))
  have e := u.trans one_le_two
  have m : Integrable (fun t => ∑ i, M i t) volume :=
    integrable_finsetSum _ fun i _ => (SectionDecay.integrable.mul_const _).const_mul _
  have j := slope_zero h F p u
  simp_rw [shift_eq,← j.2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := shifted W v F y) (F' := slope W v F y) (ball_mem_nhds (0:ℝ) zero_lt_one)
    (Eventually.of_forall fun x => ?_) ?_ j.1.aestronglyMeasurable
    (Eventually.of_forall fun t x hx => ?_) m
    (Eventually.of_forall fun t x _ => SectionTransport.derivative (W t y) t v F x)).2
  · unfold shifted
    simpa only [add_zero] using h.meas 0 (x • v) F y p e
  · unfold shifted
    simpa only [zero_smul,sub_zero] using integrable h F p e
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [add_zero,shifted] using local_estimate l b t (P i F) p le_rfl e
    (show ‖(0 : Times k)‖ ≤ ‖v‖ by simp) (unit v hx.le)

omit [CompleteSpace E] in
theorem transport (h : Family W v) (F : Tests k) (y : ℝ) (p : 0 < y) (u : y ≤ 1) :
    HasDerivAt (J W F) (∑ i, (I * v i) • J W (P i F) y) y := by
  have c := (analytic h F p u).hasDerivAt
  have a : HasDerivAt (fun x : ℝ => (x:ℂ) + down y) (1:ℂ) 0 := by
    simpa only [ofReal_one] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.add_const (down y))
  have m := c.scomp_of_eq (0:ℝ) a (by simp)
  simp only [one_smul,Function.comp_def] at m
  have b : HasDerivAt down (-I) y := by
    unfold down
    simpa only [ofReal_one,one_mul] using ((hasDerivAt_id' y).ofReal_comp.mul_const (-I))
  have q := c.scomp y b
  have r := m.unique (horizontal h F p u)
  rw [r,Finset.smul_sum] at q
  have j : along W v F ∘ down = J W F := by
    funext a
    simp [along,down,J]
  rw [j] at q
  simpa only [← Complex.coe_smul,ofReal_neg,smul_smul,neg_mul_neg] using q

end
end FromAxioms.TimeKernel
