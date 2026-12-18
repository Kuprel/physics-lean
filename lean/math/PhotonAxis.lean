import math.PhotonIntegral
import math.WeakAlignment

/-!
# Evaluation of the regularized scalar null-cone kernel

A spatial isometry preserves the energy cutoff and aligns the separation
with the third axis. The two null frequencies then integrate independently.
The result applies in the original frame, with the same regulator for
every pair of spacetime points.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory Real Matrix SpinFrame Wigner ScalarField VacuumModes

def axis (x : Four) : Four := ![x 0,0,0,radius x]

theorem align (x : Four) : ∃ R : timeKeeping,
    (∀ q, (toMatrix R *ᵥ q) 0 = q 0) ∧ toMatrix R *ᵥ axis x = x := by
  have e : Forces.ksq (axis x) = Forces.ksq x := by
    have h : radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := Real.sq_sqrt (by positivity)
    simp [Forces.ksq_eq,axis]
    nlinarith
  obtain ⟨R,h,_,t,eq⟩ := WeakField.spatial_match x (axis x) rfl e
  have pos : 0 < R 0 0 := by
    have a := t (Pi.single 0 1)
    simpa [Matrix.mulVec_single] using (show 0 < (R *ᵥ Pi.single 0 1) 0 by rw [a];simp)
  exact ⟨mkFrame R h pos,t,eq⟩

def smooth (ε : ℝ) (q : Four) := Real.exp (-ε * q 0)
def value (ε : ℝ) (x : Four) :=
  ∫ p, (smooth ε (cone p) : ℂ) * character (cone p) x ∂MaxwellPackets.μ

theorem smooth_integrable {ε : ℝ} (he : 0 < ε) :
    Integrable (fun p => smooth ε (cone p)) MaxwellPackets.μ := by
  have m := ScalarField.square_integrable he 0 0
  have k := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have i : Integrable (SpectralBoost.damp ε) quadrant := by
    simpa only [SpinorPackets.square] using k
  exact i.comp_fst MaxwellPackets.angleMeasure

theorem transported (R : timeKeeping) (x : Four) (e : toMatrix R *ᵥ axis x = x) (q : Four) :
    (toMatrix R *ᵥ q) ⬝ᵥ (Gauge.metric *ᵥ x) = q ⬝ᵥ (Gauge.metric *ᵥ axis x) := by
  calc
    _ = (toMatrix R *ᵥ q) ⬝ᵥ (Gauge.metric *ᵥ (toMatrix R *ᵥ axis x)) := by rw [e]
    _ = _ := by
      rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
        (isFrame_toMatrix R).eq]

theorem paired_axis (x : Four) (p : Point) :
    cone p ⬝ᵥ (Gauge.metric *ᵥ axis x) =
      -(p.1.1 + p.1.2)*x 0 + (p.1.1-p.1.2)*radius x := by
  have z : cone p 3 = p.1.1-p.1.2 := rfl
  simp [dotProduct,Fin.sum_univ_four,Gauge.metric,axis,cone_energy,z,Matrix.vecHead,Matrix.vecTail]
  ring

theorem on_axis (ε : ℝ) (x : Four) : value ε x = value ε (axis x) := by
  obtain ⟨R,h,e⟩ := align x
  have rule (q : Four) :
      character (toMatrix R *ᵥ q) x = character q (axis x) := by
    have m := transported R x e q
    rw [character,character,m]
  unfold value
  rw [← PhotonCone.invariant_frame R (fun q => (smooth ε q : ℂ) * character q x)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [rule,smooth,h]

theorem plane (ε : ℝ) (x : Four) (p : Point) :
    (smooth ε (cone p) : ℂ) * character (cone p) (axis x) =
      wave ((x 0 : ℂ) - ε * Complex.I) (radius x) p.1 := by
  have d := paired_axis x p
  rw [character,d,smooth,cone_energy,Complex.ofReal_exp,wave,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem evaluate (ε : ℝ) (x : Four) :
    value ε x = (4*(π:ℂ)^2) * modes ((x 0 : ℂ) - ε * Complex.I) (radius x) := by
  let _ : SFinite quadrant := by unfold quadrant;infer_instance
  have e : value ε (axis x) = ∫ p : Point,
      wave ((x 0 : ℂ) - ε * Complex.I) (radius x) p.1 * (1:ℂ) ∂MaxwellPackets.μ := by
    simp only [value,mul_one,plane]
  have nn : 4*(π:ℂ)^2 ≠ 0 := mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  rw [on_axis ε x,e,integral_prod_mul _ (fun _ => (1:ℂ)),modes,mul_div_cancel₀ _ nn]
  simp [MaxwellPackets.angleMeasure,SpinorPackets.angleMeasure,Measure.real]

theorem formula {ε : ℝ} (he : 0 < ε) (x : Four) :
    value ε x = 1 / ((radius x : ℂ)^2 - ((x 0 : ℂ) - ε * Complex.I)^2) := by
  rw [evaluate,(two_point (z := (x 0 : ℂ) - ε * Complex.I) (by simpa using he) _).2,
    ← mul_div_assoc, mul_div_mul_left]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero))

end
end Theory.MaxwellReadings.LightKernel
