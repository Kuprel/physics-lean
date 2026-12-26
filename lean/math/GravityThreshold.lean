import math.GravitonHelicities
import math.GravityPole

/-!
# Constant term of the static two-graviton cut

Divide in x², retaining the full dependence on both pole locations.
The inverted tail makes the remainder jointly continuous through zero.
-/
namespace Theory.GravityCut
noncomputable section
open Real MeasureTheory Filter Set Topology

def A (a b : ℝ) := 4+a^2+b^2
def B (a b : ℝ) := 6 + A a b * (a^2+b^2) - a^2*b^2
def C (a b : ℝ) := 1 + (h a * h b)^2 - B a b * (a^2*b^2)
def D (a b : ℝ) := -4 + A a b * (a^2*b^2) - B a b * (a^2+b^2)

def regular (a b x : ℝ) :=
  x^4 - A a b * x^2 + B a b -
    (C a b * x^2 + D a b) / ((1+a^2*x^2)*(1+b^2*x^2))

theorem division {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    kernel a b x = twoPoles a b (C a b) (D a b) x + regular a b x := by
  unfold kernel numerator den twoPoles regular
  rw [add_assoc,add_sub_cancel]
  field_simp
  unfold C D B A
  ring

theorem joint : Continuous (fun z : (ℝ × ℝ) × ℝ => regular z.1.1 z.1.2 z.2) := by
  unfold regular C D B A h
  exact Continuous.sub (by fun_prop)
    (Continuous.div₀ (by fun_prop) (by fun_prop) (fun _ => by positivity))

def hard (a b : ℝ) := (∫ x in (0:ℝ)..1, regular a b x) / (h a * h b)
def soft (a b : ℝ) := singular a b (C a b) (D a b) / (h a * h b)

theorem regular_cont (a b : ℝ) : Continuous (regular a b) :=
  joint.comp (show Continuous (fun x : ℝ => ((a,b),x)) by fun_prop)

theorem separate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cut a b = 2*(soft a b + hard a b) := by
  have hc := regular_cont a b
  rw [reduce ha hb,funext (division ha hb),intervalIntegral.integral_add
    ((twoPoles_cont ha hb _ _).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_twoPoles ha hb,soft,hard]
  ring

theorem soft_odd (a b : ℝ) : soft (-a) (-b) = -soft a b := by
  simp only [soft,singular,C,D,B,A,h,neg_sq,← neg_add,
    mul_neg,neg_mul,div_neg_eq_neg_div]
  ring

theorem hard_cont : Continuous (fun z : ℝ × ℝ => hard z.1 z.2) := by
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun z : ℝ × ℝ => regular z.1 z.2) joint 0 1
  exact hc.div (by unfold h; fun_prop) (fun _ => by unfold h; positivity)

theorem hard_zero : hard 0 0 = 41/5 := by
  have f (x : ℝ) : regular 0 0 x = x^4 - 6*x^2 + 10 := by
    norm_num [regular,A,B,C,D,h]
    ring
  have d : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t => t^5/5 - 2*t^3 + 10*t) (regular 0 0 x) x := by
    intro x _
    have e := hasDerivAt_id' x
    refine ((((e.pow 5).div_const 5).sub ((e.pow 3).const_mul 2)).add
      (e.const_mul 10)).congr_deriv ?_
    rw [f]
    ring
  have hc := regular_cont 0 0
  rw [hard,intervalIntegral.integral_eq_sub_of_hasDerivAt d (hc.intervalIntegrable _ _)]
  norm_num [h]

/-- Both mass ratios can tend independently to zero, including along
the equal-mass line. No expansion of the integrand at x = 0 is used. -/
theorem threshold :
    Tendsto (fun z : ℝ × ℝ => cut z.1 z.2 / 2 - soft z.1 z.2)
      (𝓝[Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)] (0,0)) (𝓝 (41/5)) := by
  rw [← hard_zero]
  refine (hard_cont.continuousWithinAt (x := (0,0))).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [separate (show 0 < z.1 from hz.1) (show 0 < z.2 from hz.2)]
  ring

end
end Theory.GravityCut
