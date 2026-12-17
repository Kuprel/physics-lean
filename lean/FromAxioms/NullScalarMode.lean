import FromAxioms.NullCoherentSymbol

/-!
# A smooth positive-momentum core for the null scalar

Use smooth momentum profiles supported in a compact subinterval of
the positive half-line. The factor of p converts the profile to a
rapidity wave function. In particular, restricting the scalar field
to this core involves no zero-momentum distribution.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

structure Mode where
  f : ℝ → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  forward : tsupport f ⊆ Ioi 0

namespace Mode

variable (v : Mode)

def value (p : ℝ) := (p:ℂ) * v.f p

theorem value_cont : Continuous v.value := continuous_ofReal.mul v.smooth.continuous

theorem value_smooth : ContDiff ℝ ∞ v.value := by
  exact (ofRealCLM.contDiff).mul v.smooth

theorem value_compact : HasCompactSupport v.value := v.compact.mul_left

theorem vanish {p : ℝ} (h : p ≤ 0) : v.f p = 0 :=
  image_eq_zero_of_notMem_tsupport (fun a => h.not_gt (v.forward a))

theorem absent {p : ℝ} (h : p ≤ 0) : v.value p = 0 := by rw [value,v.vanish h,mul_zero]

def amplitude (s : ℝ) := v.value (momentum s)

theorem continuous : Continuous v.amplitude :=
  v.value_cont.comp (by unfold momentum; fun_prop)

theorem compact_rapidity : HasCompactSupport v.amplitude := by
  let g := fun p : ℝ => Real.log p / 2
  have c : ContinuousOn g (tsupport v.f) := by
    refine (Real.continuousOn_log.mono (fun p hp => ?_)).div_const 2
    exact (ne_of_gt (v.forward hp))
  apply HasCompactSupport.intro (v.compact.image_of_continuousOn c)
  intro s h
  have a : momentum s ∉ tsupport v.f := by
    intro b
    refine h ⟨_,b,?_⟩
    simp [g,momentum,Real.log_pow]
  simp [amplitude,value,image_eq_zero_of_notMem_tsupport a]

theorem integrable : Integrable v.amplitude :=
  v.continuous.integrable_of_hasCompactSupport v.compact_rapidity

theorem square : MemLp v.amplitude 2 volume :=
  v.continuous.memLp_of_hasCompactSupport v.compact_rapidity

def ket : Longitudinal := v.square.toLp _

theorem ket_ae : ⇑v.ket =ᵐ[volume] v.amplitude := v.square.coeFn_toLp

theorem momentum_deriv (s : ℝ) : HasDerivAt momentum (2 * momentum s) s := by
  convert! (Real.hasDerivAt_exp s).pow 2 using 1
  unfold momentum
  norm_num
  ring

theorem momentum_image : momentum '' univ = Ioi 0 := by
  ext p
  constructor
  · rintro ⟨s,_,rfl⟩
    exact momentum_pos _
  intro hp
  refine ⟨Real.log p / 2,mem_univ _,?_⟩
  rw [momentum,sq,← Real.exp_add,add_halves,Real.exp_log hp]

theorem momentum_inj : Function.Injective momentum := by
  intro x y h
  exact Real.exp_injective ((sq_eq_sq₀ (Real.exp_pos x).le (Real.exp_pos y).le).mp h)

theorem jacobian (g : ℝ → ℂ) (h : ∀ p ≤ 0, g p = 0) :
    (∫ p, g p) = 2 * ∫ s, (momentum s:ℂ) * g (momentum s) := by
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (momentum_deriv s).hasDerivWithinAt) momentum_inj.injOn g
  rw [momentum_image,setIntegral_univ,setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))
    (fun p hp => h p (le_of_not_gt hp))] at e
  rw [e,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [abs_of_pos (mul_pos two_pos (momentum_pos _)),real_smul,ofReal_mul,ofReal_ofNat,
    mul_assoc]

def potential (ℏ u : ℝ) :=
  I * κ ℏ * ∫ s, unit (-momentum s * u) * v.amplitude s

theorem potential_eq (ℏ u : ℝ) :
    v.potential ℏ u = I * κ ℏ / 2 * ∫ p : ℝ, LightFront.unit (-p*u) * v.f p := by
  rw [potential,jacobian (fun p => LightFront.unit (-p*u) * v.f p)
    (fun p h => by simp only [v.vanish h,mul_zero]),← mul_assoc,
    div_mul_cancel₀ _ (by norm_num)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => by simp only [amplitude,value,mul_left_comm]

end Mode

end
end FromAxioms.NullStress
