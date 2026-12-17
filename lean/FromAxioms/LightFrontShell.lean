import FromAxioms.WedgeCorrelation

/-!
# A light-front chart for the positive mass shell

Write p₊ = exp(2s) and 4p₊p₋ = m² + |k|². The measure
ds dk is dp₊ dk/(2p₊). A boost translates s by half its rapidity.
Rescaling the two transverse integration variables by exp(-s) in
the decay estimate covers the massless case as well.
-/
namespace FromAxioms.LightFrontShell
noncomputable section
open MeasureTheory Real WedgeWave WedgeDecay WedgeCorrelation

abbrev Parameters := ℝ × (ℝ × ℝ)
def measure : Measure Parameters := volume.prod (volume.prod volume)

def point (m : ℝ) (z : Parameters) : X :=
  ((exp z.1 ^ 2, (m^2 + z.2.1^2 + z.2.2^2) * exp (-z.1)^2/4),z.2)

theorem continuous (m : ℝ) : Continuous (point m) := by unfold point;fun_prop

theorem shell (m : ℝ) (z : Parameters) :
    4 * (point m z).1.1 * (point m z).1.2 = m^2 + (point m z).2.1^2 + (point m z).2.2^2 := by
  simp only [point,exp_neg]
  field_simp

theorem transport (m t : ℝ) :
    boost t ∘ point m = point m ∘ Prod.map (fun s => t/2+s) id := by
  funext z
  have e (s : ℝ) : exp s ^ 2 = exp (2*s) := by rw [two_mul,exp_add,sq]
  simp only [Function.comp_apply,boost,point,Prod.map,id_eq,e]
  rw [show 2*(t/2+z.1) = t+2*z.1 by ring,
    show 2* -(t/2+z.1) = -t + 2*(-z.1) by ring,exp_add,exp_add]
  congr 2
  ring

theorem flip (m : ℝ) :
    transverse ∘ point m = point m ∘ Prod.map id Neg.neg := by
  funext z
  simp [transverse,point]

def line (x : ℝ) := (1+x^2)⁻¹

def majorant (z : Parameters) :=
  64 * line (exp z.1 ^ 2) *
    (line (exp (-z.1)*z.2.1) * line (exp (-z.1)*z.2.2))

theorem bound {p q u v : ℝ} (hu : u^2 ≤ 4*q) (hv : v^2 ≤ 4*q) :
    (1+(p^2)^2+(q^2)^2)⁻¹ ≤ 64 * line p * (line u * line v) := by
  have e : (1+u^2)*(1+v^2) ≤ 32*(1+q^2) := by
    calc
      _ ≤ (1+4*q)*(1+4*q) := by gcongr;nlinarith [sq_nonneg u]
      _ ≤ _ := by nlinarith [sq_nonneg (4*q-1)]
  have b : (1+p^2)*((1+u^2)*(1+v^2)) ≤ 64*(1+(p^2)^2+(q^2)^2) := by
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+p^2)).trans
    nlinarith only [sq_nonneg (p^2-1),sq_nonneg (q^2-1),sq_nonneg (p^2-q^2)]
  unfold line
  rw [mul_assoc 64,← mul_inv,← mul_inv,← div_eq_mul_inv,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact b

theorem weight_le (m : ℝ) (z : Parameters) : ‖weight 2 (point m z)‖ ≤ majorant z := by
  rw [weight,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  apply bound
  · simp only [point,mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (exp (-z.1))) (add_nonneg (sq_nonneg m) (sq_nonneg z.2.2))]
  simp only [point,mul_pow]
  nlinarith [mul_nonneg (sq_nonneg (exp (-z.1))) (add_nonneg (sq_nonneg m) (sq_nonneg z.2.1))]

theorem decay (s : ℝ) : line (exp s^2) * exp s^2 ≤ line s := by
  unfold line
  rw [← div_eq_inv_mul,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rcases le_total 0 s with h|h
  · have b : 1+s^2 ≤ exp s^2 := by nlinarith [add_one_le_exp s,exp_pos s]
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans (by nlinarith)
  have b : 1+(-s)^2 ≤ exp (-s)^2 := by nlinarith [add_one_le_exp (-s),exp_pos (-s)]
  rw [neg_sq,exp_neg,inv_pow,← one_div,le_div_iff₀ (by positivity)] at b
  nlinarith [sq_nonneg (exp s ^ 2)]

theorem finite_majorant : Integrable majorant measure := by
  have cl : Continuous line := continuous_const.add (continuous_id.pow 2) |>.inv₀
    (fun x => by change 1+x^2 ≠ 0; positivity)
  have i : Integrable line := integrable_inv_one_add_sq
  have c : Continuous majorant := by unfold majorant;fun_prop
  unfold measure
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun s => ?_
    have j := i.comp_mul_left' (exp_pos (-s)).ne'
    exact (j.mul_prod j).const_mul (64 * line (exp s^2))
  have nn (z : Parameters) : 0 ≤ majorant z := by unfold majorant line;positivity
  let C := ∫ u, line u
  have k (s : ℝ) :
      (∫ z, ‖majorant (s,z)‖ ∂(volume.prod volume)) =
        (64*C^2) * (line (exp s^2)*exp s^2) := by
    simp_rw [Real.norm_of_nonneg (nn _)]
    change (∫ z : ℝ × ℝ, 64 * line (exp s ^ 2) *
      (line (exp (-s)*z.1) * line (exp (-s)*z.2)) ∂(volume.prod volume)) = _
    rw [integral_const_mul,integral_prod_mul (fun u => line (exp (-s)*u))
      (fun u => line (exp (-s)*u)),Measure.integral_comp_mul_left,exp_neg,inv_inv,
      abs_of_pos (exp_pos s),smul_eq_mul]
    unfold C
    ring
  simp_rw [k]
  apply Integrable.const_mul
  refine i.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (by unfold line;positivity)]
  exact decay s

def spectrum (m : ℝ) : Spectrum where
  μ := measure.map (point m)
  forward := by
    apply (ae_map_iff (continuous m).measurable.aemeasurable (by unfold cone;measurability)).mpr
    refine ae_of_all _ fun z => ?_
    simp only [cone,Set.mem_ofPred_eq,point]
    constructor <;> positivity
  tempered := by
    refine ⟨2,(integrable_map_measure (by unfold weight;fun_prop)
      (continuous m).measurable.aemeasurable).mpr ?_⟩
    exact finite_majorant.mono' (by unfold Function.comp weight;have := continuous m;fun_prop)
      (ae_of_all _ (weight_le m))
  invariant t := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) (t/2)).prod
      (MeasurePreserving.id ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    rw [Measure.map_map (by unfold boost;fun_prop) (continuous m).measurable,transport,
      ← Measure.map_map (continuous m).measurable h.measurable]
    exact congrArg (Measure.map (point m)) h.map_eq
  rotation := by
    have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    rw [Measure.map_map (by unfold transverse;fun_prop) (continuous m).measurable,flip,
      ← Measure.map_map (continuous m).measurable h.measurable]
    exact congrArg (Measure.map (point m)) h.map_eq

theorem mass_shell (m : ℝ) : MassShell (spectrum m) m := by
  unfold MassShell spectrum
  exact (ae_map_iff (continuous m).measurable.aemeasurable
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet).mpr (ae_of_all _ (shell m))

end
end FromAxioms.LightFrontShell
