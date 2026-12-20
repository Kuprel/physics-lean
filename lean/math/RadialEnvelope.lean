import math.HolographyBenchmarks

/-!
# A uniform second-order bound for radial windows

We first control a product of factors between zero and one. Integration
against the gamma density costs a factor of at most two in the quadratic
error. The same bound then holds for any product of the normalized
windows, with additive first-order loss.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real UnsolvedTargets.HeightProbe

structure Estimate (c a x : ℝ) : Prop where
  loss : 0 ≤ a
  nonneg : 0 ≤ x
  le : x ≤ 1
  lo : 1-a ≤ x
  hi : x ≤ 1-a+c*a^2

variable {a b c x y h : ℝ}

theorem Estimate.mul (u : Estimate c a x) (v : Estimate c b y) (hc : 1 ≤ c) :
    Estimate c (a+b) (x*y) := by
  refine ⟨add_nonneg u.loss v.loss,mul_nonneg u.nonneg v.nonneg,
    mul_le_one₀ u.le v.nonneg v.le,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr v.le),u.lo,v.lo]
  have p := mul_le_mul_of_nonneg_right u.hi v.nonneg
  have q := mul_le_mul_of_nonneg_left (show 1-y ≤ b by linarith [v.lo]) u.loss
  have r := mul_le_mul_of_nonneg_left v.le (mul_nonneg (zero_le_one.trans hc) (sq_nonneg a))
  have s := mul_le_mul_of_nonneg_right hc (mul_nonneg u.loss v.loss)
  linarith [v.hi,mul_nonneg u.loss v.loss]

theorem factor_bound (hx : 0 ≤ x) : Estimate 1 x (1+x)⁻¹ := by
  have h : 0 < 1+x := by positivity
  refine ⟨hx,by positivity,inv_le_one_of_one_le₀ (by linarith),?_,?_⟩
  · rw [← one_div,le_div_iff₀ h]
    nlinarith
  rw [inv_le_iff_one_le_mul₀ h]
  nlinarith [pow_nonneg hx 3]

theorem attenuation (p : ℕ) (hx : 0 ≤ x) : Estimate 1 (p*x) ((1+x)⁻¹^p) := by
  induction p with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    constructor <;> norm_num
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul (factor_bound hx) le_rfl

def density (m : ℕ) (x : ℝ) := x^m * exp (-x)

theorem density_int (m : ℕ) : IntegrableOn (density m) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m:ℝ)+1) (by positivity)
  unfold density
  simpa only [add_sub_cancel_right,Real.rpow_natCast,mul_comm] using h

theorem density_mass (m : ℕ) : ∫ x in Ioi 0, density m x = (m.factorial:ℝ) := by
  rw [← Gamma_nat_eq_factorial,Gamma_eq_integral (by positivity),add_sub_cancel_right]
  simp only [density,Real.rpow_natCast,mul_comm]

def window (m p : ℕ) (h x : ℝ) := density m x * ((1+x/h^2)⁻¹)^p

theorem integrable (m p : ℕ) (h : ℝ) : IntegrableOn (window m p h) (Ioi 0) := by
  refine (density_int m).mono' ?_ ?_
  · unfold window density
    exact (by fun_prop : Measurable (fun x : ℝ => x^m*exp (-x)*((1+x/h^2)⁻¹)^p)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have d : 0 ≤ density m x := by unfold density; positivity
  have r := attenuation p (show 0 ≤ x/h^2 by positivity)
  rw [Real.norm_eq_abs,window,abs_of_nonneg (mul_nonneg d r.nonneg)]
  exact mul_le_of_le_one_right d r.le

theorem window_nonneg (m p : ℕ) (h : ℝ) :
    0 ≤ ∫ x in Ioi 0, window m p h x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  unfold window density
  positivity

theorem window_le (m p : ℕ) (h : ℝ) :
    (∫ x in Ioi 0, window m p h x) ≤ (m.factorial:ℝ) := by
  rw [← density_mass]
  refine integral_mono_ae (integrable m p h) (density_int m) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  apply mul_le_of_le_one_right (show 0 ≤ density m x by unfold density; positivity)
  exact (attenuation p (show 0 ≤ x/h^2 by positivity)).le

theorem bounds (m p : ℕ) (h : ℝ) :
    let r := (p:ℝ)/h^2
    let I := ∫ x in Ioi 0, window m p h x
    (m.factorial:ℝ) - r*(m+1).factorial ≤ I ∧
    I ≤ (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial := by
  intro r I
  let f := fun x => density m x - r*density (m+1) x
  let g := fun x => f x + r^2*density (m+2) x
  have hf : IntegrableOn f (Ioi 0) :=
    (density_int m).sub ((density_int (m+1)).const_mul r)
  have hg : IntegrableOn g (Ioi 0) :=
    hf.add ((density_int (m+2)).const_mul (r^2))
  have u : (∫ x in Ioi 0, f x) = (m.factorial:ℝ) - r*(m+1).factorial := by
    unfold f
    rw [integral_sub (density_int _) ((density_int _).const_mul _),
      integral_const_mul,density_mass,density_mass]
  have v : (∫ x in Ioi 0, g x) =
      (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial := by
    unfold g
    rw [integral_add hf ((density_int _).const_mul _),integral_const_mul,u,density_mass]
  have z (x : ℝ) (hx : 0 < x) : f x ≤ window m p h x ∧ window m p h x ≤ g x := by
    have a := attenuation p (show 0 ≤ x/h^2 by positivity)
    have d : 0 ≤ density m x := by unfold density; positivity
    have k : f x = density m x * (1-p*(x/h^2)) := by
      unfold f density r
      rw [pow_succ]
      ring
    have l : g x = density m x * (1-p*(x/h^2)+1*(p*(x/h^2))^2) := by
      rw [show g x = f x + r^2*density (m+2) x from rfl,k]
      unfold density r
      rw [pow_add]
      ring
    rw [k,l]
    exact ⟨mul_le_mul_of_nonneg_left a.lo d,mul_le_mul_of_nonneg_left a.hi d⟩
  constructor
  · rw [← u]
    apply integral_mono_ae hf (integrable m p h)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (z x hx).1
  rw [← v]
  apply integral_mono_ae (integrable m p h) hg
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (z x hx).2

theorem window_estimate (w : Window) (h : ℝ) :
    Estimate 2 (w.loss/h^2) (w.value h) := by
  rcases w with ⟨m,p⟩
  let I := ∫ x in Ioi 0, window m p h x
  let r := (p:ℝ)/h^2
  have d : 0 < (m.factorial:ℝ) := by positivity
  change Estimate 2 ((p:ℝ)*(m+1:ℝ)/h^2) (I/(m.factorial:ℝ))
  have e : (p:ℝ)*(m+1:ℝ)/h^2 = r*((m:ℝ)+1) := by unfold r; ring
  rw [e]
  have k := bounds m p h
  change (m.factorial:ℝ) - r*(m+1).factorial ≤ I ∧
    I ≤ (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial at k
  rw [Nat.factorial_succ (m+1),Nat.factorial_succ m] at k
  push_cast at k
  refine ⟨by unfold r; positivity,div_nonneg (window_nonneg m p h) d.le,
    (div_le_one d).mpr (window_le m p h),(le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_⟩
  · linarith [k.1]
  have u : 0 ≤ r^2*(m:ℝ)*(m+1:ℝ)*m.factorial := by positivity
  linarith [k.2]

theorem term_estimate (t : Term) (h : ℝ) :
    Estimate 2 (t.loss/h^2) (t.a.value h*t.b.value h*t.c.value h) := by
  rw [Term.loss,add_div,add_div]
  exact ((window_estimate t.a h).mul (window_estimate t.b h) (by norm_num)).mul
    (window_estimate t.c h) (by norm_num)

end
end Theory.RadialEnvelope
