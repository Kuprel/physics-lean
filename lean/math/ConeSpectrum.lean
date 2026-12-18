import math.MaxwellRainich
import math.WordReadings

/-!
# Fourier support in the closed future cone

Use the same future cone as the dominant energy condition. Test a
bounded continuous function against integrable functions annihilating
the forward characters. Multiplying such functions adds their allowed
momenta. This formulation needs no convolution of distributions.
-/
namespace Theory.ConeSpectrum
noncomputable section
open MeasureTheory SpinFrame Electrodynamics TranslationAlgebra WordReadings
open scoped FourierTransform SchwartzMap RealInnerProductSpace

theorem future_interval (q : Four) :
    Future q ↔ 0 ≤ q 0 ∧ Wigner.interval q ≤ 0 := by
  rw [future_iff]
  apply and_congr_right
  intro _
  simp only [Fin.sum_univ_three,Wigner.interval,show (1:Fin 3).succ = 2 from rfl,
    show (2:Fin 3).succ = 3 from rfl,Fin.succ_zero_eq_one]
  constructor <;> intro h <;> linarith

theorem zero : Future 0 := by simp [future_interval,Wigner.interval]

theorem add {q k : Four} (hq : Future q) (hk : Future k) : Future (q+k) := by
  rw [future_iff] at *
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => q i.succ) (fun i => k i.succ)).trans
      (mul_le_mul hq.2 hk.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  have bound := (sq_le_sq.mp h).trans_eq (abs_of_nonneg (mul_nonneg hq.1 hk.1))
  refine ⟨add_nonneg hq.1 hk.1,?_⟩
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith only [hq.2,hk.2,(abs_le.mp bound).2]

def mode (q : Four) (L : Parameter) := Complex.exp ((L q : ℂ) * Complex.I)

theorem mode_continuous : Continuous (fun p : Four × Parameter => mode p.1 p.2) := by
  unfold mode
  fun_prop

theorem mode_norm (q : Four) (L : Parameter) : ‖mode q L‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

def wave (q : Four) (x : V) := mode q (phase x)

theorem continuous : Continuous (fun p : Four × V => wave p.1 p.2) :=
  mode_continuous.comp (continuous_fst.prodMk (phase_continuous.comp continuous_snd))

theorem norm (p : Four) (x : V) : ‖wave p x‖ = 1 := mode_norm _ _

theorem plus (p q : Four) (x : V) : wave (p+q) x = wave p x * wave q x := by
  simp only [wave,mode,map_add,Complex.ofReal_add,add_mul,Complex.exp_add]

def Vanishes (u : V → ℂ) : Prop :=
  ∀ q, Future q → (∫ x, u x * wave q x) = 0

theorem integrable_char {u : V → ℂ} (h : Integrable u) (q : Four) :
    Integrable (fun x => u x * wave q x) := by
  have c : Continuous (wave q) := by
    change Continuous (fun x : V => wave q x)
    simp only [wave,mode,phase_apply]
    fun_prop
  exact h.norm.mono' (h.aestronglyMeasurable.mul c.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp only [norm_mul,norm,mul_one,le_refl])

theorem Vanishes.shift {u : V → ℂ} (h : Vanishes u) {q : Four} (hq : Future q) :
    Vanishes (fun x => u x * wave q x) := by
  intro k hk
  simp_rw [mul_assoc,← plus]
  exact h _ (add hq hk)

structure Supported (F : Parameter → ℂ) : Prop where
  continuous : Continuous F
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C
  cancel : ∀ u : V → ℂ, Integrable u → Vanishes u → (∫ x, u x * F (phase x)) = 0

variable {F G : Parameter → ℂ}

theorem Supported.integrable {u : V → ℂ} (h : Supported F) (a : Integrable u) :
    Integrable (fun x => u x * F (phase x)) := by
  obtain ⟨C,_,e⟩ := h.bounded
  refine (a.norm.mul_const C).mono' (a.aestronglyMeasurable.mul (h.continuous.comp phase_continuous).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (e (phase x)) (norm_nonneg _)

theorem constant (c : ℂ) : Supported (fun _ => c) := by
  refine ⟨continuous_const,⟨‖c‖,norm_nonneg _,fun _ => le_rfl⟩,?_⟩
  intro u _ h
  have e : (∫ x, u x) = 0 := by simpa [wave,mode] using h _ zero
  rw [integral_mul_const,e,zero_mul]

theorem Supported.add (h : Supported F) (k : Supported G) :
    Supported (fun x => F x + G x) := by
  obtain ⟨a,ha,b⟩ := h.bounded
  obtain ⟨c,hc,d⟩ := k.bounded
  refine ⟨h.continuous.add k.continuous,⟨a+c,add_nonneg ha hc,
    fun x => (norm_add_le _ _).trans (add_le_add (b x) (d x))⟩,?_⟩
  intro u hu e
  simp_rw [mul_add]
  rw [integral_add (h.integrable hu) (k.integrable hu),h.cancel u hu e,k.cancel u hu e,add_zero]

theorem Supported.mul (h : Supported F) (k : Supported G) :
    Supported (fun x => F x * G x) := by
  obtain ⟨a,ha,b⟩ := h.bounded
  obtain ⟨c,hc,d⟩ := k.bounded
  refine ⟨h.continuous.mul k.continuous,⟨a*c,mul_nonneg ha hc,fun x => ?_⟩,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (b x) (d x) (norm_nonneg _) ha
  · intro u hu e
    simp_rw [← mul_assoc]
    apply k.cancel _ (h.integrable hu)
    intro q hq
    simp_rw [mul_right_comm (u _) (F _)]
    exact h.cancel _ (integrable_char hu q) (e.shift hq)

theorem Supported.off_cone (h : Supported F) {f : 𝓢(V, ℂ)} (loc : localized f) :
    (∫ x : V, F (phase x) * (𝓕 f) x) = 0 := by
  simp_rw [mul_comm (F _)]
  apply h.cancel _ (𝓕 f).integrable
  intro q hq
  have ae : ∀ᵐ p ∂Measure.dirac q, p ∈ FutureSpectrum.cone :=
    (ae_dirac_iff FutureSpectrum.closed.measurableSet).mpr ((future_interval q).mp hq)
  simpa [charFunDual_apply,wave,mode,mul_comm] using WordReadings.off_cone ae f loc

end
end Theory.ConeSpectrum
