import FromAxioms.FermiDOS

/-!
# Differentiation of thermal averages

Write p = (k_B T/E_F, μ/E_F). At each thermal coordinate x the
cutoff energy is p.2 + x p.1. The Fermi window supplies an integrable
majorant of the integrands and their first derivatives on every
bounded set of parameters.
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

abbrev Params := ℝ × ℝ
abbrev Form := Params →L[ℝ] ℝ

def L (x : ℝ) : Form :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + x • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem L_apply (x : ℝ) (p : Params) : L x p = p.2 + x*p.1 := rfl

theorem L_cont : Continuous L := by unfold L; fun_prop

theorem L_le (x) : ‖L x‖ ≤ 1 + |x| := by
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg x) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)

theorem L_bound (p : Params) (x : ℝ) : 1 + |L x p| ≤ (1+‖p‖)*(1+|x|) := by
  have h := ((L x).le_opNorm p).trans (mul_le_mul_of_nonneg_right (L_le x) (norm_nonneg p))
  rw [Real.norm_eq_abs] at h
  linarith [abs_nonneg x]

def major (C x : ℝ) := 2*(1+C)^3 * ((1+|x|)^4*K x)

theorem major_int (C) : Integrable (major C) := by
  have he : Integrable (fun x => (1+|x|)^4*K x) := by
    refine (((kernel_int.add ((moment_int 1).const_mul 4)).add
      ((moment_int 2).const_mul 6)).add (((moment_int 3).const_mul 4).add
        (moment_int 4))).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  exact he.const_mul _

structure Data (w f g : ℝ → ℝ) : Prop where
  weight : Continuous w
  limit : ∀ x, |w x| ≤ 1+|x|
  diff : ∀ z, HasDerivAt f (g z) z
  reg : Continuous g
  fn : ∀ z, |f z| ≤ 2*(1+|z|)^3
  dn : ∀ z, |g z| ≤ 2*(1+|z|)^2

def term (w f : ℝ → ℝ) (p : Params) (x : ℝ) := f (L x p) * (w x * K x)
def average (w f : ℝ → ℝ) (p : Params) := ∫ x, term w f p x
def lin (w g : ℝ → ℝ) (p : Params) (x : ℝ) : Form := (g (L x p) * (w x * K x)) • L x

namespace Data
variable {w f g : ℝ → ℝ} (h : Data w f g)
include h

theorem term_bound (p : Params) (x) : ‖term w f p x‖ ≤ major ‖p‖ x := by
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (K_pos x)]
  have hk := K_pos x
  calc
    _ ≤ 2*((1+‖p‖)*(1+|x|))^3 * ((1+|x|) * K x) := by
      refine mul_le_mul ((h.fn _).trans ?_) (mul_le_mul_of_nonneg_right (h.limit _) hk.le)
        (by positivity) (by positivity)
      gcongr
      exact L_bound p x
    _ = _ := by unfold major; ring

theorem lin_bound {p : Params} {C : ℝ} (hp : ‖p‖ ≤ C) (x) : ‖lin w g p x‖ ≤ major C x := by
  have hk := K_pos x
  have hc := (norm_nonneg p).trans hp
  rw [lin,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hk]
  have hb : 1+|L x p| ≤ (1+C)*(1+|x|) := (L_bound p x).trans (by gcongr)
  calc
    _ ≤ 2*((1+C)*(1+|x|))^2 * ((1+|x|)*K x) * (1+|x|) := by
      gcongr
      · exact (h.dn _).trans (by gcongr)
      · exact h.limit x
      · exact L_le x
    _ = 2*(1+C)^2 * ((1+|x|)^4*K x) := by ring
    _ ≤ _ := by
      unfold major
      have he : (1+C)^2 ≤ (1+C)^3 := pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
end Data


namespace Data
variable {w f g : ℝ → ℝ} (h : Data w f g)
include h

theorem measurable (p : Params) : AEStronglyMeasurable (lin w g p) volume :=
  ((h.reg.comp (L_cont.clm_apply continuous_const)).mul
    (h.weight.mul K_cont) |>.smul L_cont).aestronglyMeasurable

theorem lin_int (p : Params) : Integrable (lin w g p) :=
  (major_int ‖p‖).mono' (h.measurable p) (Eventually.of_forall (h.lin_bound le_rfl))

theorem term_int (p : Params) : Integrable (term w f p) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (h.diff z).continuousAt)
  exact (major_int ‖p‖).mono' (((hc.comp (L_cont.clm_apply continuous_const)).mul
    (h.weight.mul K_cont)).aestronglyMeasurable) (Eventually.of_forall (h.term_bound p))

theorem deriv_term (p : Params) (x : ℝ) :
    HasFDerivAt (fun q => term w f q x) (lin w g p x) p := by
  have he := ((h.diff _).comp_hasFDerivAt p (L x).hasFDerivAt).mul_const (w x * K x)
  rw [smul_smul,mul_comm (w x*K x)] at he
  exact he

theorem diff_average (p : Params) :
    HasFDerivAt (average w f) (∫ x, lin w g p x) p := by
  have hs := continuous_norm.continuousAt.eventually (gt_mem_nhds
    (show ‖p‖ < ‖p‖+1 by linarith))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := term w f) (F' := lin w g)
    (eventually_iff.mp hs) (Eventually.of_forall fun q => (h.term_int q).aestronglyMeasurable)
    (h.term_int p) (h.measurable p) (Eventually.of_forall fun x _ hq => h.lin_bound hq.le x)
    (major_int (‖p‖+1)) (Eventually.of_forall fun x q _ => h.deriv_term q x)

theorem smooth_average : ContDiff ℝ 1 (average w f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (h.diff_average p).differentiableAt,?_⟩
  have he : fderiv ℝ (average w f) = (fun p => ∫ x, lin w g p x) :=
    funext fun p => (h.diff_average p).fderiv
  rw [he,continuous_iff_continuousAt]
  intro p
  have hs := continuous_norm.continuousAt.eventually (gt_mem_nhds
    (show ‖p‖ < ‖p‖+1 by linarith))
  exact continuousAt_of_dominated (F := lin w g) (Eventually.of_forall h.measurable)
    (hs.mono fun _ hq => Eventually.of_forall (h.lin_bound hq.le)) (major_int (‖p‖+1))
    (Eventually.of_forall fun x =>
      (((h.reg.comp (L x).continuous).mul continuous_const).smul continuous_const).continuousAt)

theorem applied (p v : Params) :
    fderiv ℝ (average w f) p v = ∫ x, g (L x p) * (w x * K x) * L x v := by
  rw [(h.diff_average p).fderiv,ContinuousLinearMap.integral_apply (h.lin_int p)]
  rfl
end Data


end
end FromAxioms.FermiGas
