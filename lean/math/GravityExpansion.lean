import math.GravityThreshold

/-!
# The constant is a coefficient of the actual low-energy expansion

In the crossed channel t = z² and a = z / √(4m² − z²).
The two poles give an even smooth numerator over z³. Taylor expansion
distinguishes both inverse powers from the constant unitarity cut.
-/
namespace Theory.GravityCut
noncomputable section
open Real MeasureTheory Filter Set Topology Asymptotics

theorem even_derivative {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg f x
  rw [funext hf] at h
  rw [h,neg_neg]

theorem even_third {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) :
    deriv f 0 = 0 ∧ deriv (deriv (deriv f)) 0 = 0 := by
  have e (x : ℝ) : deriv (deriv f) (-x) = deriv (deriv f) x := by
    have d : (fun t => deriv f (-t)) = -deriv f := funext (even_derivative hf)
    have k := deriv_comp_neg (deriv f) x
    rw [d,deriv.neg,neg_inj] at k
    exact k.symm
  have a := even_derivative hf 0
  have b := even_derivative e 0
  rw [neg_zero] at a b
  constructor <;> linarith

theorem taylor {f : ℝ → ℝ} (h : ContDiffAt ℝ 3 f 0) (hf : ∀ x, f (-x) = f x) :
    Tendsto (fun z => (f z - (f 0 + z^2/2 * deriv (deriv f) 0))/z^3) (𝓝 0) (𝓝 0) := by
  obtain ⟨U,hU,hc⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hm : (0:ℝ) ∈ Ioo a b := ⟨ha,hb⟩
  have ht := (taylor_isLittleO (n := 3) (convex_Ioo a b) hm (hc.mono sub)).tendsto_div_nhds_zero
  have hd (n : ℕ) (hn : n ≤ 3) : iteratedDerivWithin n f (Ioo a b) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo a b) (h.of_le (by exact_mod_cast hn)) hm
  obtain ⟨e,g⟩ := even_third hf
  rw [isOpen_Ioo.nhdsWithin_eq hm] at ht
  refine ht.congr fun z => ?_
  norm_num [taylorWithinEval_succ,hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),
    iteratedDeriv_eq_iterate,Function.iterate_succ_apply,e,g,smul_eq_mul]
  ring

def speed (m z : ℝ) := (√(4*m^2-z^2))⁻¹
def tau (m z : ℝ) := z * speed m z

def scaled (u v z : ℝ) :=
  π*(C (tau u z) (tau v z) + tau u z * tau v z * D (tau u z) (tau v z)) /
  (2*speed u z*speed v z*(speed u z + speed v z)*h (tau u z)*h (tau v z))

theorem scaled_even (u v z : ℝ) : scaled u v (-z) = scaled u v z := by
  simp only [scaled,C,D,B,A,h,tau,speed,neg_sq,neg_mul z,neg_mul_neg]

theorem laurent (u v z : ℝ) :
    soft (tau u z) (tau v z) = scaled u v z / z^3 := by
  rw [soft,singular,scaled,div_div,div_div]
  congr 1
  unfold tau
  ring


theorem speed_smooth {m : ℝ} (hm : 0 < m) : ContDiffAt ℝ 3 (speed m) 0 := by
  have hn : 0 < 4*m^2-(0:ℝ)^2 := by simp; positivity
  have h : ContDiffAt ℝ 3 (fun z => 4*m^2-z^2) 0 := by fun_prop
  exact (h.sqrt hn.ne').inv (sqrt_pos.mpr hn).ne'

theorem speed_pos {m : ℝ} (hm : 0 < m) : 0 < speed m 0 := by
  simp only [speed,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero]
  positivity

variable {u v : ℝ}

theorem scaled_smooth (hu : 0 < u) (hv : 0 < v) : ContDiffAt ℝ 3 (scaled u v) 0 := by
  have su := speed_smooth hu
  have sv := speed_smooth hv
  have tu : ContDiffAt ℝ 3 (tau u) 0 := contDiffAt_id.mul su
  have tv : ContDiffAt ℝ 3 (tau v) 0 := contDiffAt_id.mul sv
  have pu := speed_pos hu
  have pv := speed_pos hv
  unfold scaled
  apply ContDiffAt.div
  · unfold C D B A h
    fun_prop
  · unfold h
    fun_prop
  · unfold h
    positivity

theorem limit_tau (hu : 0 < u) : Tendsto (tau u) (𝓝[>] 0) (𝓝[>] 0) := by
  have h := (speed_smooth hu).continuousAt
  have t : Tendsto (speed u) (𝓝[>] 0) (𝓝 (speed u 0)) := h.continuousWithinAt.tendsto
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [zero_mul] using! (tendsto_id.mono_left nhdsWithin_le_nhds).mul t
  · filter_upwards [self_mem_nhdsWithin,t.eventually (lt_mem_nhds (speed_pos hu))] with z hz he
    exact mul_pos hz he

theorem finite_part (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun z => cut (tau u z) (tau v z) / 2 -
        scaled u v 0 / z^3 - deriv (deriv (scaled u v)) 0 / (2*z))
      (𝓝[>] 0) (𝓝 (41/5)) := by
  have k : Tendsto (fun z => (tau u z,tau v z)) (𝓝[>] 0)
      (𝓝[Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)] (0,0)) := by
    rw [nhdsWithin_prod_eq]
    exact (limit_tau hu).prodMk (limit_tau hv)
  have t := (taylor (scaled_smooth hu hv) (scaled_even u v)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have a := (threshold.comp k).add t
  rw [add_zero] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 0 < z := hz
  simp only [Function.comp_apply,laurent]
  field_simp
  ring

end
end Theory.GravityCut
