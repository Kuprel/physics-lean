import math.ConcentratingPairs
import math.CoulombKernel
import math.QEDCoulomb

/-!
# Interaction of two shrinking charge distributions

Subtract both self energies before taking the limit. The kernels below
use unit charges. The integrated densities carry the actual signs.
-/
namespace Theory.CoulombProfiles
open MeasureTheory Filter Topology Real QEDCoulomb ConcentratingPairs
noncomputable section
abbrev Cloud := Space → ℝ
abbrev Two := Space × Space

structure Regular (f : Cloud) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

variable {f g : Cloud} {a b : Space} {p q : ℝ}

theorem Regular.density (hf : Regular f) : CoulombKernel.Density (fun x => ‖f x‖) := by
  refine ⟨fun x => norm_nonneg _, hf.cont.norm.measurable,
    (hf.cont.integrable_of_hasCompactSupport hf.compact).norm, ?_⟩
  apply (hf.cont.norm.pow 2).integrable_of_hasCompactSupport
  apply hf.compact.mono
  intro x hx
  exact fun he => hx (by simp [show f x = 0 from he])

def kernel (ε : ℝ) (f g : Cloud) (w : Two) :=
  weight f g w • potential 1 1 ε (w.1-w.2)

theorem integrable (hf : Regular f) (hg : Regular g) (ε : ℝ) :
    Integrable (kernel ε f g) (volume.prod volume) := by
  have h := (CoulombKernel.direct hf.density hg.density).const_mul ‖1 * 1 / (4 * π * ε)‖
  have hfm := hf.cont.measurable
  have hgm := hg.cont.measurable
  have hw : Measurable (weight f g) :=
    (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  have hp : Measurable (potential 1 1 ε) := by unfold potential; fun_prop
  refine h.mono' (hw.smul (hp.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  simp only [kernel, weight, potential, norm_smul, norm_mul, CoulombKernel.weight,
    norm_inv, norm_norm, norm_sub_rev w.2 w.1]
  exact le_of_eq (by ring)

def energy (ε : ℝ) (f : Cloud) := pair volume f f (potential 1 1 ε) / 2

def interaction (ε : ℝ) (f g : Cloud) :=
  energy ε (f+g) - energy ε f - energy ε g

theorem swap (ε : ℝ) (f g : Cloud) :
    (∫ w, kernel ε g f w ∂volume.prod volume) = ∫ w, kernel ε f g w ∂volume.prod volume := by
  rw [← integral_prod_swap (kernel ε f g)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [kernel, weight, potential, Prod.fst_swap, Prod.snd_swap,
    norm_sub_rev w.2 w.1, mul_comm (g w.1)]

/-- Polarization of the quadratic energy, with all four terms integrable. -/
theorem subtraction (hf : Regular f) (hg : Regular g) (ε : ℝ) :
    interaction ε f g = pair volume f g (potential 1 1 ε) := by
  have split : kernel ε (f+g) (f+g) =
      (kernel ε f f + kernel ε g g) + (kernel ε f g + kernel ε g f) := by
    funext w
    simp only [kernel, weight, Pi.add_apply, smul_eq_mul]
    ring
  change (∫ w, kernel ε (f+g) (f+g) w ∂volume.prod volume)/2 -
    (∫ w, kernel ε f f w ∂volume.prod volume)/2 -
    (∫ w, kernel ε g g w ∂volume.prod volume)/2 = ∫ w, kernel ε f g w ∂volume.prod volume
  rw [split, integral_add' ((integrable hf hf ε).add (integrable hg hg ε))
    ((integrable hf hg ε).add (integrable hg hf ε)), integral_add' (integrable hf hf ε)
      (integrable hg hg ε), integral_add' (integrable hf hg ε) (integrable hg hf ε), swap ε f g]
  ring

def field (ε : ℝ) (z : Space) := (1 / (4 * π * ε * ‖z‖^3)) • z
def force (ε : ℝ) (f g : Cloud) := pair volume f g (field ε)

theorem field_cont (ε : ℝ) {z : Space} (hz : z ≠ 0) : ContinuousAt (field ε) z := by
  unfold field
  simp only [div_eq_mul_inv, mul_inv]
  have h : ‖z‖^3 ≠ 0 := by positivity
  fun_prop (disch := assumption)

theorem force_eq (ε p q : ℝ) {z : Space} (hz : z ≠ 0) :
    (p*q) • field ε z = -gradient (potential p q ε) z := by
  rw [coulomb_force _ _ _ z hz, field, smul_smul, smul_smul]
  congr 1
  ring

variable {u v : ℕ → Cloud}

theorem convergence (hu : Cluster volume u a p) (hv : Cluster volume v b q)
    (cu : Controlled volume u) (cv : Controlled volume v)
    (fu : ∀ n, Regular (u n)) (fv : ∀ n, Regular (v n)) (hab : a ≠ b) (ε : ℝ) :
    Tendsto (fun n => interaction ε (u n) (v n)) atTop (𝓝 (potential p q ε (a-b))) ∧
    Tendsto (fun n => force ε (u n) (v n)) atTop (𝓝 (-gradient (potential p q ε) (a-b))) := by
  have hz := sub_ne_zero.mpr hab
  constructor
  · have h := limit hu hv cu cv (K := potential 1 1 ε) (by unfold potential; fun_prop)
      (potential_gradient 1 1 ε _ hz).continuousAt
    rw [show (p*q) • potential 1 1 ε (a-b) = potential p q ε (a-b) by
      simp only [potential,smul_eq_mul]; ring] at h
    exact h.congr fun n => (subtraction (fu n) (fv n) ε).symm
  · rw [← force_eq ε p q hz]
    exact limit hu hv cu cv (by unfold field; fun_prop) (field_cont ε hz)

end
end Theory.CoulombProfiles
