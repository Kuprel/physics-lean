import FromAxioms.WedgeTest

/-!
# Real Lorentz boosts on wedge test functions

The two null Jacobians cancel. Pullback by the inverse boost therefore
transports the Fourier packet without a density factor.
-/

namespace FromAxioms.WedgeBoost
noncomputable section
open WedgeWave WedgeTest MeasureTheory
open scoped Real ContDiff

def changeFrame (s : ℝ) : X ≃ₜ X where
  toFun := boost s
  invFun := boost (-s)
  left_inv x := by rw [← boost_add,neg_add_cancel,boost_zero]
  right_inv x := by rw [← boost_add,add_neg_cancel,boost_zero]
  continuous_toFun := by unfold boost; fun_prop
  continuous_invFun := by unfold boost; fun_prop

theorem volume_boost (s : ℝ) : MeasurePreserving (boost s) := by
  let a := fun x : ℝ => Real.exp s * x
  let b := fun x : ℝ => Real.exp (-s) * x
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have h : Measure.map (Prod.map a b) volume = volume := by
    rw [Measure.volume_eq_prod,← Measure.map_prod_map _ _ ha hb]
    unfold a b
    rw [Real.map_volume_mul_left (Real.exp_pos _).ne',Real.map_volume_mul_left (Real.exp_pos _).ne',
      Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_mul,← mul_inv,← Real.exp_add,neg_add_cancel,Real.exp_zero,inv_one,abs_one,
      ENNReal.ofReal_one,one_smul]
  refine ⟨(changeFrame s).continuous.measurable,?_⟩
  change Measure.map (Prod.map (Prod.map a b) (id : ℝ × ℝ → ℝ × ℝ)) volume = volume
  rw [Measure.volume_eq_prod,← Measure.map_prod_map _ _ (ha.prodMap hb) measurable_id,h,Measure.map_id]

def act (s : ℝ) (f : Test) : Test := by
  refine ⟨f.val ∘ boost (-s),(smooth f).comp (by unfold boost; fun_prop),?_,?_⟩
  · exact (compact f).comp_isClosedEmbedding (changeFrame (-s)).isClosedEmbedding
  intro x hx
  have h := tsupport_comp_subset_preimage f.val (changeFrame (-s)).continuous hx
  have hx' : boost (-s) x ∈ wedge := localize f h
  simpa only [← boost_add,add_neg_cancel,boost_zero] using boost_wedge s hx'

theorem apply_act (s : ℝ) (f : Test) (x : X) : (act s f).val x = f.val (boost (-s) x) := rfl

@[simp] theorem act_zero (f : Test) : act 0 f = f := by
  exact Subtype.ext (funext fun x => by simp only [apply_act,neg_zero,boost_zero])

theorem act_add (r s : ℝ) (f : Test) : act (r+s) f = act r (act s f) := by
  apply Subtype.ext
  funext x
  simp only [apply_act,← boost_add,neg_add_rev]

@[simp] theorem act_neg (s : ℝ) (f : Test) : act s (-f) = -act s f := rfl

@[simp] theorem act_vac (s : ℝ) : act s 0 = 0 := rfl

theorem wave_shift (s : ℝ) (p x : X) : wave p 0 (boost s x) = wave (boost s p) 0 x := by
  unfold wave phase boost
  push_cast
  congr 1
  ring

theorem transport (f : Test) (p : X) (s : ℝ) :
    packet (act s f) p 0 = packet f (boost s p) 0 := by
  have he : MeasurableEmbedding (boost s) := (changeFrame s).toMeasurableEquiv.measurableEmbedding
  rw [packet,← (volume_boost s).integral_comp he,packet]
  simp only [apply_act,← boost_add,neg_add_cancel,boost_zero,wave_shift]

end
end FromAxioms.WedgeBoost
