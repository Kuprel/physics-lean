import FromAxioms.RindlerProduct
import FromAxioms.BoostSpectrum

/-!
# Inertial and wedge modes of the massless scalar in 1+1 dimensions

Use u = T − X for the outgoing sector. The incoming sector is its spatial
reflection. Boolean false denotes the right wedge, true the left, with
future time on both sides. Fix the phase by making the coefficient of
the near positive-frequency mode real and positive.
-/
namespace FromAxioms.RindlerWaves
noncomputable section
open MeasureTheory Complex RindlerProduct BoostSpectrum BoostLaplace
open scoped ComplexConjugate

def radius (b : Bool) (x : ℝ) := Real.exp (if b then -(2*Real.pi*x) else 2*Real.pi*x)
def time (b : Bool) (τ x : ℝ) := radius b x * Real.sinh τ
def space (b : Bool) (τ x : ℝ) := (if b then -radius b x else radius b x) * Real.cosh τ
def coord (b : Bool) (τ x : ℝ) := time b τ x - space b τ x

theorem null (b : Bool) (τ x : ℝ) :
    coord b τ x = if b then Real.exp (-(2*Real.pi*x-τ)) else -Real.exp (2*Real.pi*x-τ) := by
  cases b <;> simp only [coord,time,space,radius,Real.sinh_eq,Real.cosh_eq,
    Bool.false_eq_true,if_false,if_true,sub_eq_add_neg,neg_add_rev,neg_neg,Real.exp_add] <;> ring

theorem reflection (b : Bool) (τ x : ℝ) :
    time b τ x + space b τ x = coord (!b) τ (-x) := by
  cases b <;> simp [coord,time,space,radius,sub_eq_add_neg]

/-- The normal time lapse is ρ and the induced line element is 2πρ dx. -/
theorem slice (b : Bool) (x : ℝ) :
    0 < radius b x ∧ HasDerivAt (fun t => time b t x) (radius b x) 0 ∧
    HasDerivAt (space b 0) (2*Real.pi*radius b x) x := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · simpa [time] using ((hasDerivAt_id' (0:ℝ)).sinh.const_mul (radius b x))
  · have h := (hasDerivAt_id' x).const_mul (2*Real.pi)
    unfold space
    cases b
    · simpa [radius,mul_comm] using h.exp
    · simpa [radius,mul_comm] using! h.neg.exp.neg

theorem free (f : ℝ → ℂ) (T X : ℝ) :
    deriv (fun t => deriv (fun r => f (r-X)) t) T =
      deriv (fun x => deriv (fun y => f (T-y)) x) X ∧
    deriv (fun t => deriv (fun r => f (r+X)) t) T =
      deriv (fun x => deriv (fun y => f (T+y)) x) X := by
  simp only [deriv_comp_sub_const,deriv_comp_const_sub,deriv_comp_add_const,deriv_comp_const_add,
    and_true]
  rw [show (fun x => -deriv f (T-x)) = -(fun x => deriv f (T-x)) from rfl,
    deriv.neg,deriv_comp_const_sub,neg_neg]

def ratio (s : ℝ) := Real.exp (-(Real.pi*s))
def signed (s : ℝ) (b : Bool) := if b then -s else s
def raw (s : ℝ) (b : Bool) (u : ℝ) :=
  ((scale s:ℂ)⁻¹ * (Real.exp (-(Real.pi*s/2)) : ℂ)) * wave (signed s b) 0 u

theorem positive_raw (s : ℝ) (b : Bool) : Positive (raw s b) := by
  intro f hf
  obtain ⟨h,e⟩ := positive (signed s b) f hf
  simp only [raw,mul_assoc,integral_const_mul,e,mul_zero,and_true]
  exact (h.const_mul _).const_mul _

theorem smooth (s : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) : ContDiffAt ℝ 2 (raw s b) u := by
  have hz : z 0 u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa [z] using hu))
  have h : AnalyticAt ℂ (fun v : ℂ => v ^ power (signed s b)) (z 0 u) :=
    analyticAt_id.cpow analyticAt_const hz
  exact contDiffAt_const.mul ((h.contDiffAt.restrict_scalars ℝ).comp u
    (show ContDiffAt ℝ 2 (z 0) u by
      exact contDiffAt_const.add (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)))

theorem phase (s L : ℝ) :
    wave s 0 (-Real.exp L) = (Real.exp (Real.pi*s/2) : ℂ) *
      Complex.exp (I*s*L) ∧
    wave s 0 (Real.exp L) = (Real.exp (-(Real.pi*s/2)) : ℂ) *
      Complex.exp (I*s*L) := by
  have h₁ : z 0 (-Real.exp L) = (Real.exp L:ℂ) * -I := by simp [z,mul_comm]
  have h₂ : z 0 (Real.exp L) = (Real.exp L:ℂ) * I := by simp [z,mul_comm]
  have hn := ofReal_ne_zero.mpr (Real.exp_pos L).ne'
  rw [wave,wave,h₁,h₂,cpow_def_of_ne_zero (mul_ne_zero hn (neg_ne_zero.mpr I_ne_zero)),
    cpow_def_of_ne_zero (mul_ne_zero hn I_ne_zero),log_ofReal_mul (Real.exp_pos _) (neg_ne_zero.mpr I_ne_zero),
    log_ofReal_mul (Real.exp_pos _) I_ne_zero,Real.log_exp,log_I,log_neg_I,
    ofReal_exp,ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  unfold power
  push_cast
  constructor
  · congr 1
    linear_combination (-Real.pi*s/2 : ℂ) * I_sq
  · congr 1
    linear_combination (Real.pi*s/2 : ℂ) * I_sq


theorem restriction (s : ℝ) (b d : Bool) (τ x : ℝ) :
    raw s b (coord d τ x) =
      if b = d then mode s τ x else (ratio s : ℂ) * mode (-s) τ x := by
  let L := 2 * Real.pi * x - τ
  have h₁ : (Real.exp (-(Real.pi*s/2)):ℂ) * (Real.exp (Real.pi*s/2):ℂ) = 1 := by
    rw [← ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,ofReal_one]
  have h₂ : (Real.exp (-(Real.pi*s/2)):ℂ) * (Real.exp (-(Real.pi*s/2)):ℂ) = ratio s := by
    rw [← ofReal_mul,← Real.exp_add,ratio]
    congr 2
    ring
  have e : scale (-s) = scale s := by simp [scale]
  rw [raw,null,mode,mode,e,plane,plane,← show L = 2*Real.pi*x-τ from rfl]
  cases b <;> cases d <;> simp only [signed,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false, (phase s L).1,(phase (-s) (-L)).2,
    (phase (-s) L).1,(phase s (-L)).2, ofReal_neg,mul_neg,neg_mul,neg_div,neg_neg]
  · linear_combination (scale s : ℂ)⁻¹ * Complex.exp (I*s*L) * h₁
  · linear_combination (scale s : ℂ)⁻¹ * Complex.exp (-(I*s*L)) * h₂
  · linear_combination (scale s : ℂ)⁻¹ * Complex.exp (-(I*s*L)) * h₂
  · linear_combination (scale s : ℂ)⁻¹ * Complex.exp (I*s*L) * h₁

end
end FromAxioms.RindlerWaves
