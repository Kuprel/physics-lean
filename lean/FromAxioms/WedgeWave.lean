import FromAxioms.StripIntegral

/-!
# Free scalar plane waves in the right wedge

Use null coordinates (x¹ + x⁰, x¹ − x⁰) and two transverse coordinates.
The dual null coordinates are (p⁰ − p¹)/2 and (p⁰ + p¹)/2. Each leg of
the two-point function takes half of the boost, so the angle on a leg
runs from 0 to π. Positivity of both null momenta makes the complex
plane waves contractive throughout this half turn.
-/

namespace FromAxioms.WedgeWave
noncomputable section
open ModularStrip Complex MeasureTheory Set
open scoped Real ComplexConjugate ContDiff

abbrev X := (ℝ × ℝ) × (ℝ × ℝ)
def wedge : Set X := {x | 0 < x.1.1 ∧ 0 < x.1.2}
def cone : Set X := {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2}
def transverse (p : X) : X := (p.1,-p.2)
def boost (s : ℝ) (x : X) : X := ((Real.exp s * x.1.1,Real.exp (-s) * x.1.2),x.2)

theorem boost_add (r s : ℝ) (x : X) : boost (r+s) x = boost r (boost s x) := by
  simp [boost,Real.exp_add, mul_assoc,mul_left_comm]

@[simp] theorem boost_zero (x : X) : boost 0 x = x := by simp [boost]

theorem boost_wedge (r : ℝ) {x : X} (hx : x ∈ wedge) : boost r x ∈ wedge :=
  ⟨mul_pos (Real.exp_pos _) hx.1,mul_pos (Real.exp_pos _) hx.2⟩

def twist (z : ℂ) := exp (π * I * z)

theorem twist_edge (t : ℝ) : twist (edge t) = Real.exp (-π*t) := by
  rw [twist,edge,ofReal_exp,ofReal_mul,ofReal_neg]
  congr 1
  linear_combination (π:ℂ) * t * I_sq

theorem twist_turn (t : ℝ) : twist (1 + edge t) = -twist (edge t) := by
  rw [twist,mul_add,mul_one,exp_add,exp_pi_mul_I,neg_one_mul]
  rfl

theorem twist_pos {z : ℂ} (hz : z ∈ strip) : 0 ≤ (twist z).im := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  rw [twist,exp_im]
  apply mul_nonneg (Real.exp_pos _).le
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz.1)
    (mul_le_of_le_one_right Real.pi_pos.le hz.2)

def phase (p : X) (z : ℂ) (x : X) : ℂ :=
  I * (twist z * p.1.1 * x.1.1 - (twist z)⁻¹ * p.1.2 * x.1.2 -
    (p.2.1:ℂ) * x.2.1 - (p.2.2:ℂ) * x.2.2)

def wave (p : X) (z : ℂ) (x : X) := exp (phase p z x)

theorem bound {p x : X} (hp : p ∈ cone) (hx : x ∈ wedge) {z : ℂ} (hz : z ∈ strip) :
    ‖wave p z x‖ ≤ 1 := by
  have h := twist_pos hz
  have k : (twist z)⁻¹.im ≤ 0 := by
    rw [inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (normSq_nonneg _)
  rw [wave,norm_exp,Real.exp_le_one_iff]
  simp only [phase,mul_re,I_re,zero_mul,I_im,one_mul,sub_im,mul_im,ofReal_im,ofReal_re,
    mul_zero,zero_add,add_zero,sub_zero,zero_sub,neg_nonpos]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg k hp.2) hx.2.le).trans
      (mul_nonneg (mul_nonneg h hp.1) hx.1.le))

theorem flip (p : X) (t : ℝ) (x : X) :
    wave p (1 + edge t) x = conj (wave (transverse p) (edge t) x) := by
  simp only [wave,← exp_conj,phase,transverse,Prod.fst_neg,Prod.snd_neg,twist_turn,
    twist_edge,inv_neg,ofReal_neg,map_mul,map_sub,map_inv₀,map_neg,conj_ofReal,conj_I]
  congr 1
  ring

theorem real_wave (p : X) (t : ℝ) (x : X) :
    wave p (edge t) x = wave (boost (-π*t) p) 0 x := by
  simp [wave,phase,boost,twist_edge,show twist 0 = 1 by simp [twist], Real.exp_neg]

theorem analytic (p x : X) : Differentiable ℂ (fun z => wave p z x) := by
  unfold wave phase twist
  fun_prop (disch := intro; exact exp_ne_zero _)

theorem cont : Continuous (fun q : (X × ℂ) × X => wave q.1.1 q.1.2 q.2) := by
  unfold wave phase twist
  fun_prop (disch := intro; exact exp_ne_zero _)

def linearPhase (p : X) (z : ℂ) : X →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := phase p z
      map_add' := by intro x y; simp [phase]; ring
      map_smul' := by intro c x; simp [phase,real_smul]; ring }

theorem gradient (p x : X) (z : ℂ) :
    HasFDerivAt (wave p z) (wave p z x • linearPhase p z) x :=
  (linearPhase p z).hasFDerivAt.cexp

end
end FromAxioms.WedgeWave
