import FromAxioms.RindlerWaves

/-!
# Two independent positive-frequency modes and their KG coefficients

Each inertial boost mode has positive boost frequency in its own wedge
and negative boost frequency in the other. Normalize the resulting
two-component column using the signs in the Klein–Gordon integral.
-/
namespace FromAxioms.RindlerMixing
noncomputable section
open MeasureTheory RindlerProduct RindlerWaves
open BoostSpectrum (Positive)
open scoped ComplexConjugate

variable {s : ℝ}

def α (s : ℝ) := (Real.sqrt (1 - ratio s ^ 2))⁻¹
def β (s : ℝ) := α s * ratio s

theorem gap (hs : 0 < s) : 0 < 1 - ratio s ^ 2 := by
  have h : ratio s < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos hs))
  have h' : 0 < ratio s := Real.exp_pos _
  nlinarith

theorem pos (hs : 0 < s) : 0 < α s ∧ 0 < β s := by
  have ha : 0 < α s := inv_pos.mpr (Real.sqrt_pos.mpr (gap hs))
  exact ⟨ha,mul_pos ha (Real.exp_pos _)⟩

theorem norm (hs : 0 < s) : α s ^ 2 - β s ^ 2 = 1 := by
  rw [β,mul_pow,← mul_one_sub,α,inv_pow,Real.sq_sqrt (gap hs).le,inv_mul_cancel₀ (gap hs).ne']

theorem unique (hs : 0 < s) {a b : ℝ} (h : 0 < a) (mix : b = a * ratio s)
    (unit : a^2 - b^2 = 1) : a = α s ∧ b = β s := by
  have eq : (a^2 - α s ^ 2) * (1 - ratio s ^ 2) = 0 := by
    have hn := norm hs
    rw [β] at hn
    rw [mix] at unit
    linear_combination unit - hn
  have e := (sq_eq_sq₀ h.le (pos hs).1.le).mp (sub_eq_zero.mp
    ((mul_eq_zero.mp eq).resolve_right (gap hs).ne'))
  exact ⟨e,by rw [mix,e,β]⟩

def inertial (s : ℝ) (b : Bool) (u : ℝ) := (α s:ℂ) * raw s b u

theorem positive (s : ℝ) (b : Bool) : Positive (inertial s b) := by
  intro f hf
  obtain ⟨h,e⟩ := positive_raw s b f hf
  simp only [inertial,mul_assoc,integral_const_mul,e,mul_zero,and_true]
  exact h.const_mul _

def side (s : ℝ) (b d : Bool) : Wave := fun τ x => inertial s b (coord d τ x)

theorem near (s : ℝ) (b : Bool) : side s b b = (α s:ℂ) • mode s := by
  funext τ x
  simp [side,inertial,restriction]

theorem far (s : ℝ) (b : Bool) : side s b (!b) = (β s:ℂ) • mode (-s) := by
  funext τ x
  cases b <;> simp [side,inertial,restriction,β,mul_assoc]

theorem kg_scale (a s : ℝ) (f : Test) :
    kg ((a:ℂ) • mode s) (packet f) = (a:ℂ) * kg (mode s) (packet f) := by
  have hd (x : ℝ) : velocity ((a:ℂ) • mode s) x = a * velocity (mode s) x :=
    ((mode_deriv s 0 x).const_mul (a:ℂ)).deriv.trans (by rw [velocity,(mode_deriv s 0 x).deriv])
  rw [kg,kg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [current,hd,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  ring

/-- The KG pairing against independent packets in the two wedges.
The minus sign is the norm of the conjugate mode. -/
theorem projection (hs : 0 < s) (b : Bool) (f g : Test) :
    kg (side s b b) (packet f) + kg (side s b (!b)) (packet g) =
      (α s:ℂ) * coefficient f s - (β s:ℂ) * coefficient g (-s) := by
  rw [near,far,kg_scale,kg_scale,(normalized hs f).1,(normalized hs g).2,mul_neg,sub_eq_add_neg]

/-- Invert the change of basis on both halves of the null axis. -/
theorem inverse (hs : 0 < s) (b d : Bool) (τ x : ℝ) :
    (α s:ℂ) * side s b d τ x - (β s:ℂ) * conj (side s (!b) d τ x) =
      if b = d then mode s τ x else 0 := by
  have hn : (α s:ℂ)^2 - (β s:ℂ)^2 = 1 := by exact_mod_cast norm hs
  by_cases h : b = d
  · subst d
    have e : side s (!b) b = (β s:ℂ) • mode (-s) := by simpa using far s (!b)
    rw [near,e,if_pos rfl]
    simp only [Pi.smul_apply,smul_eq_mul,negative,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    linear_combination mode s τ x * hn
  · have e : d = !b := by cases b <;> cases d <;> simp_all
    rw [if_neg h,e,near,far]
    simp only [Pi.smul_apply,smul_eq_mul,negative,map_mul,Complex.conj_ofReal]
    ring

end
end FromAxioms.RindlerMixing
