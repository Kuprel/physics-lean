import FromAxioms.NullWedgePackets

/-!
# A bounded continuation excludes compact negative frequency bands

Use the exponential parametrization of the upper half-plane by the
unit strip. Multiply by a positive frequency to compensate a lower
bound on the spectral support. At the middle of the strip the Laplace
transform of a strictly negative band exceeds its total mass.
-/
namespace FromAxioms.PositiveTranslation
noncomputable section
open ModularStrip WedgeWave NullWedge Complex MeasureTheory Filter Topology Set
open scoped Real

def osc (p : ℝ) (z : ℂ) := exp (I * p * z)

theorem decay {p : ℝ} (hp : 0 ≤ p) {z : ℂ} (hz : z ∈ strip) :
    ‖osc p (twist z)‖ ≤ 1 := by
  rw [osc,norm_exp,Real.exp_le_one_iff]
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,
    mul_zero,sub_zero,zero_add,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hp (twist_pos hz))

theorem carrier {R : ℝ} (hR : 0 ≤ R) :
    Regular (fun z => osc R (twist z)) := by
  have d : Differentiable ℂ (fun z => osc R (twist z)) := by unfold osc twist;fun_prop
  exact ⟨⟨d.differentiableOn,d.continuous.continuousOn⟩,1,fun _ hz => decay hR hz⟩

theorem mul_regular {F G : ℂ → ℂ} (h : Regular F) (k : Regular G) :
    Regular (fun z => F z * G z) := by
  obtain ⟨p,hp⟩ := h.bound
  obtain ⟨q,hq⟩ := k.bound
  exact ⟨⟨h.hol.differentiableOn.mul k.hol.differentiableOn,
    h.hol.continuousOn.mul k.hol.continuousOn⟩,
    p*q,fun z hz => (norm_mul _ _).le.trans (mul_le_mul (hp z hz)
      (hq z hz) (norm_nonneg _) ((norm_nonneg _).trans (hp z hz)))⟩

theorem no_band {ν : Measure (ℝ × ℝ)} {R ε c : ℝ} (hR : 0 ≤ R) (he : 0 < ε)
    (i : Integrable Prod.snd ν) (h : ∀ᵐ u ∂ν, 0 ≤ u.2 ∧
      (u.2 = 0 ∨ (0 ≤ u.1 + R ∧ u.1 ≤ -ε)))
    (m : (∫ u, u.2 ∂ν) = c) {f g : ℝ → ℂ} (b : Boundary f g)
    (l : ∀ t, ‖f t‖ ≤ c) (r : ∀ t, ‖g t‖ ≤ c)
    (a : ∀ t, f t = ∫ u, ↑u.2 * osc u.1 (twist (edge t)) ∂ν) :
    c ≤ 0 := by
  by_contra! hc
  obtain ⟨F,hF,hf,hg⟩ := b
  let G := fun u : ℝ × ℝ => fun z => (↑u.2 : ℂ) * osc (u.1+R) (twist z)
  have bound : ∀ᵐ u ∂ν, ∀ z ∈ strip, ‖G u z‖ ≤ u.2 := by
    filter_upwards [h] with u hu z hz
    rcases hu.2 with e|e
    · simp [G,e]
    unfold G
    rw [mul_comm,norm_mul,norm_real,Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left hu.1 (decay e.1 hz)
  have K : Regular (fun z => ∫ u, G u z ∂ν) := by
    refine StripIntegral.regular ?_ (ae_of_all _ fun _ => ?_) i bound
    · unfold Function.uncurry G osc twist;fun_prop
    unfold G osc twist
    fun_prop
  have k : EqOn (fun z => F z * osc R (twist z)) (fun z => ∫ u, G u z ∂ν) strip := by
    apply (mul_regular hF (carrier hR)).unique K
    intro t
    rw [hf,a,← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp only [G,osc,ofReal_add,mul_add,add_mul,exp_add,mul_assoc]
  let z : ℂ := 1/2
  have hz : z ∈ strip := by
    change z.re ∈ Icc (0:ℝ) 1
    norm_num [z]
  have wz : twist z = I := by
    rw [twist,show (π:ℂ)*I*z = ↑π/2*I by unfold z;ring,exp_pi_div_two_mul_I]
  have ez (p : ℝ) : osc p (twist z) = ↑(Real.exp (-p)) := by
    rw [wz,osc,mul_right_comm,I_mul_I,ofReal_exp,ofReal_neg,neg_one_mul]
  have eq : F z * osc R (twist z) = ∫ u, G u z ∂ν := k hz
  rw [ez] at eq
  have v := hF.estimate hc (fun t => by rw [hf];exact l t)
    (fun t => by rw [hg];exact r t) z hz
  have u : (∫ p, (G p z).re ∂ν) ≤ c * Real.exp (-R) := by
    have ig : Integrable (fun p => G p z) ν :=
      i.mono' (by unfold G osc;fun_prop) (bound.mono fun _ b => b _ hz)
    rw [show (∫ p, (G p z).re ∂ν) = (∫ p, G p z ∂ν).re from integral_re ig,
      ← eq,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right ((re_le_norm _).trans v) (Real.exp_pos _).le
  have low : c * Real.exp (ε-R) ≤ ∫ p, (G p z).re ∂ν := by
    have ig : Integrable (fun p => G p z) ν :=
      i.mono' (by unfold G osc;fun_prop) (bound.mono fun _ b => b _ hz)
    rw [← m,← integral_mul_const]
    refine integral_mono_ae (i.mul_const _) ig.re ?_
    filter_upwards [h] with p hp
    simp only [G,ez,← ofReal_mul,ofReal_re]
    rcases hp.2 with e|e
    · rw [e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [e.2])) hp.1
  exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith : -R < ε-R)) hc).not_ge
    (low.trans u)

end
end FromAxioms.PositiveTranslation
