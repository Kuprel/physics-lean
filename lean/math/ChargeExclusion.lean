import math.ChargeStrip

/-!
# Removing low energies from the real-edge bound of the strip
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open BoostAxis
open scoped ComplexConjugate
variable {r t : ℝ} {z : ℂ} {p : V} {ν : Measure V} [IsFiniteMeasure ν]

variable {a b m : ℝ}

def slice (a : ℝ) := {p : V | p 3 ∈ Ioo 0 a}

theorem slice_open (a : ℝ) : IsOpen (slice a) :=
  isOpen_Ioo.preimage (show Continuous (fun p : V => p 3) by fun_prop)

theorem detects (u : p ∈ slice a) : 0 < multiplier (π/a) p := by
  have j : 0 < p 3 := u.1
  have y : 0 < a := j.trans u.2
  have l : π/a*p 3 ≤ π := by
    rw [div_mul_eq_mul_div,div_le_iff₀ y]
    exact mul_le_mul_of_nonneg_left u.2.le pi_pos.le
  have v := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) l (by positivity)
  rw [cos_zero] at v
  exact sub_pos.mpr v

theorem weighted_integrable (t : ℝ) : Integrable (multiplier t) ν := by
  refine Integrable.of_bound (by unfold multiplier; fun_prop) 2 (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (multiplier_range t p).1]
  exact (multiplier_range t p).2

theorem midpoint_lower (h : ∀ᵐ p ∂ν, future p) (u : 0 < ν (slice a)) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 ≤ r →
      exp (-r*a)*d ≤ ‖response ν r (π/a) mid‖ := by
  let t := π/a
  have i : Integrable (multiplier t) ν := weighted_integrable _
  have j (p : V) : 0 ≤ multiplier t p := (multiplier_range _ _).1
  refine ⟨∫ p in slice a, multiplier t p ∂ν,?_,fun r q => ?_⟩
  · exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ j) i.integrableOn).mpr
      (u.trans_le (measure_mono fun _ v => ⟨(detects v).ne',v⟩))
  let g (p : V) := exp (-r*p 3)*multiplier t p
  have e (p : V) : 0 ≤ g p := mul_nonneg (exp_pos _).le (j p)
  have l : Integrable g ν := by
    refine i.mono' (by unfold g multiplier; fun_prop) ?_
    filter_upwards [h] with p v
    rw [Real.norm_eq_abs,abs_of_nonneg (e p)]
    exact mul_le_of_le_one_left (j _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q) v.2))
  have k : response ν r t mid = ↑(∫ p, g p ∂ν) := by
    unfold response mid g
    simp_rw [wave_mid,integral_complex_ofReal]
  change _ ≤ ‖response ν r t mid‖
  rw [k,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg e),← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := slice a) l (ae_of_all _ e))
  apply setIntegral_mono_on (i.const_mul _).integrableOn l.integrableOn (slice_open a).measurableSet
  intro p hp
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2.le (neg_nonpos.mpr q))) (j _)

def Edge (ν : Measure V) (m : ℝ) :=
  ∀ b : ℝ, 0 < b → b < m → ∀ K t : ℝ, ∀ᶠ r : ℝ in atTop,
    ∀ s ∈ Icc (-K) K, ‖response ν r t s‖ ≤ exp (-b*r)

theorem midpoint_bound (h : ∀ᵐ p ∂ν, future p) (k : Edge ν m)
    (p : 0 < b) (q : b < m) (t : ℝ) :
    ∀ᶠ r : ℝ in atTop, exp (b*r) * ‖response ν r t mid‖ ≤ max (ν.real univ * 2) 1 := by
  obtain ⟨c,j,l⟩ := exists_between q
  obtain ⟨K,y,i⟩ := barrier_large j
  filter_upwards [eventually_ge_atTop 0,k c (p.trans j) l K t] with r hr o
  have d (w : ℂ) (u : w.re ∈ Icc (-K) K) (v : w.im = 0 ∨ w.im = π) :
      ‖response ν r t w‖ ≤ exp (-c*r) := by
    rw [response_edges ν r t v]
    exact o _ u
  have u (w : ℂ) (v : w.im ∈ Icc 0 π) : ‖response ν r t w‖ ≤ ν.real univ * 2 :=
    response_bound h hr t v
  refine le_trans ?_ (rectangle_bound y (p.trans j).le hr (response_regular h hr t K) u d)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right i hr).trans_eq (by ring))

theorem slice_null (h : ∀ᵐ p ∂ν, future p) (k : Edge ν m)
    (p : 0 < a) (u : a < m) : ν (slice a) = 0 := by
  by_contra w
  obtain ⟨b,f,g⟩ := exists_between u
  obtain ⟨d,v,q⟩ := midpoint_lower h (pos_of_ne_zero w)
  have x := (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr f))).atTop_mul_const v
  obtain ⟨r,hr,o,z⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((midpoint_bound h k (p.trans f) g (π/a)).and
      (x.eventually_gt_atTop (max (ν.real univ * 2) 1)))).exists
  apply z.not_ge
  refine le_trans ?_ o
  change exp ((b-a)*r)*d ≤ _
  rw [show (b-a)*r = b*r + -r*a by ring,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q r hr) (exp_pos _).le

theorem excluded (h : ∀ᵐ p ∂ν, future p) (k : Edge ν m) :
    ν (slice m) = 0 := by
  by_contra w
  obtain ⟨p,l,u⟩ := Measure.nonempty_inter_support_of_pos (pos_of_ne_zero w)
  obtain ⟨a,j,g⟩ := exists_between (show p 3 < m from l.2)
  have v := (Measure.mem_support_iff_forall p).mp u _ ((slice_open a).mem_nhds
    (show p ∈ slice a from ⟨l.1,j⟩))
  exact v.ne' (slice_null h k (l.1.trans j) g)

end
end Theory.ChargeDecay
