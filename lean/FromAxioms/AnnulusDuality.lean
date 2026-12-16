import FromAxioms.AnnulusSpectrum
import FromAxioms.TwistWeights

/-!
# Annulus duality and the cutoff correction

Use the annulus with circumference 2π and width W. The open energies
include the factor 2π². In the closed channel the two chiral vacuum
energies follow from the stress transformation under exp. The input
is equality of partition functions in the two channels at each width,
before any replication or normalization. See Cardy and Tonni,
arXiv:1608.01283, section 2, equations (19)–(22).
-/
namespace FromAxioms.Annulus
open Filter Set Topology Real TwistWeights
noncomputable section
variable {ι κ : Type*} {c : ℝ}

theorem exp_schwarzian (x : ℝ) : schwarzian exp x = -1/2 := by
  have h : logDerivative exp = fun _ => 1 := by
    funext t
    simp [logDerivative,Real.deriv_exp]
  rw [schwarzian,h,deriv_const]
  norm_num

/-- The vacuum is separated off from the nonzero closed-channel
energies. B is the product of the two vacuum boundary overlaps. -/
structure Channels (ι κ : Type*) (c : ℝ) where
  states : Spectrum ι
  excited : Series κ
  positive : ∀ i, 0 < excited.energy i
  B : ℝ
  vacuum : 0 < B
  shift : ℝ
  chiral : ℝ
  stress : ∀ x, chiral = c/12 * schwarzian exp x
  dual : ∀ W : ℝ, 0 < W → exp (shift/W) * states.Z (1/W) =
    exp (-2*chiral*W) * (B + excited.Z W)

namespace Channels
variable (C : Channels ι κ c) {W n : ℝ}

def overlap (W : ℝ) := C.B + C.excited.Z W
def correction (W : ℝ) := log (C.overlap W) + (W*C.excited.D W)/C.overlap W

theorem anomaly : -2*C.chiral = c/12 := by
  rw [C.stress 0,exp_schwarzian]
  ring

theorem pos (hw : 0 < W) : 0 < C.overlap W := by
  have h := mul_pos (exp_pos (C.shift/W)) (C.states.pos (one_div_pos.mpr hw))
  rw [C.dual _ hw] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem log_partition (hw : 0 < W) : log (C.states.Z (1/W)) =
    c/12*W + log (C.overlap W) - C.shift/W := by
  have e := congrArg log (C.dual W hw)
  rw [C.anomaly,log_mul (exp_pos _).ne' (C.states.pos (one_div_pos.mpr hw)).ne',
    log_mul (exp_pos _).ne' (show C.B+C.excited.Z W ≠ 0 from (C.pos hw).ne'),log_exp,log_exp] at e
  unfold overlap
  linarith

theorem powers (hw : 0 < W) (hn : 0 < n) :
    log (C.states.moment (1/W) n) =
      -(c/12)*W*(n-1/n) + log (C.overlap (W/n)) - n*log (C.overlap W) := by
  rw [C.states.log_moment (one_div_pos.mpr hw) hn,
    show n*(1/W) = 1/(W/n) by field_simp,C.log_partition (div_pos hw hn),C.log_partition hw,
    div_div_eq_mul_div]
  ring

theorem derivative (hw : 0 < W) :
    (C.states.D (1/W) / C.states.Z (1/W)) * (-1/W^2) =
      c/12 + C.excited.D W / C.overlap W - C.shift * (-1/W^2) := by
  have inv : HasDerivAt (fun w : ℝ => 1/w) (-1/W^2) W := by
    simpa only [one_div] using! (hasDerivAt_id' W).inv hw.ne'
  have ht := one_div_pos.mpr hw
  have d := ((C.states.diff ht).log (C.states.pos ht).ne').comp W inv
  have h := ((((hasDerivAt_id' W).const_mul (c/12)).add
    (((C.excited.diff hw).const_add C.B).log (C.pos hw).ne')).sub (inv.const_mul C.shift))
  simp only [mul_one] at h
  apply d.unique
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hw] with w he
  change log (C.states.Z (1/w)) = _
  rw [C.log_partition he]
  simp only [Pi.sub_apply,Pi.add_apply,mul_one_div,overlap]

theorem entropy (hw : 0 < W) :
    C.states.entropy (1/W) = c/6*W + C.correction W := by
  rw [Spectrum.entropy,(C.states.entropy_sum (one_div_pos.mpr hw)).tsum_eq,
    C.log_partition hw,correction]
  have e := congrArg (fun v => W*v) (C.derivative hw)
  rw [mul_left_comm,show W*(-1/W^2) = -(1/W) by field_simp,
    mul_sub,mul_left_comm W C.shift,show W*(-1/W^2) = -(1/W) by field_simp] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

theorem overlap_limit : Tendsto C.overlap atTop (𝓝 C.B) := by
  simpa only [overlap,add_zero] using! (C.excited.decay C.positive).const_add C.B

theorem correction_limit : Tendsto C.correction atTop (𝓝 (log C.B)) := by
  have h := (C.overlap_limit.log C.vacuum.ne').add
    ((C.excited.decay_rate C.positive).div C.overlap_limit C.vacuum.ne')
  rwa [zero_div,add_zero] at h

theorem scaling : Tendsto (fun W => C.states.entropy (1/W) - c/6*W) atTop (𝓝 (log C.B)) := by
  refine C.correction_limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with W hw
  rw [C.entropy hw,add_sub_cancel_left]
end Channels
end
end FromAxioms.Annulus
