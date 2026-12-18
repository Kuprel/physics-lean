import math.MuonKinematics
import math.BeamFlux

/-!
# The angular Jacobian for massless three-body phase space

Change the relative cosine into the total energy u at fixed r,s.
Work on open intervals so collinear endpoints and the square-root
singularity cause no differentiability assumptions there.
-/
namespace Theory.MuonDecay
open MeasureTheory Set Real PacketScattering
noncomputable section

def triangle (r s : ℝ) := {u : ℝ | r < u/2 ∧ s < u/2 ∧ u/2 < r+s}

def cosine (r s u : ℝ) := ((u-r-s)^2-r^2-s^2)/(2*r*s)
def jacobian (r s u : ℝ) := (u-r-s)/(r*s)

variable {r s c u : ℝ}

theorem measurable (r s : ℝ) : MeasurableSet (triangle r s) := by
  unfold triangle
  simp only [ofPred_and]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) measurable_const))

theorem in_triangle (hr : 0 < r) (hs : 0 < s) (hc : c ∈ Ioo (-1:ℝ) 1) :
    energy r s c ∈ triangle r s := by
  obtain ⟨l,h⟩ := recoil_bounds hr hs hc
  obtain ⟨a,b⟩ := abs_lt.mp l
  simp only [triangle,mem_ofPred_eq,energy]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem angle (hr : 0 < r) (hs : 0 < s) (hu : u ∈ triangle r s) :
    cosine r s u ∈ Ioo (-1:ℝ) 1 := by
  obtain ⟨a,b,t⟩ := hu
  have hp : 0 < u-r-s := by linarith
  have l : (r-s)^2 < (u-r-s)^2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hp,abs_lt]; constructor <;> linarith)
  have h : (u-r-s)^2 < (r+s)^2 := by nlinarith
  rw [cosine,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem back (hr : 0 < r) (hs : 0 < s) (hu : u ∈ triangle r s) :
    recoil r s (cosine r s u) = u-r-s := by
  obtain ⟨a,b,_⟩ := hu
  rw [recoil,cosine,mul_div_cancel₀ _ (by positivity : 2*r*s ≠ 0)]
  rw [show r^2 + s^2 + ((u-r-s)^2-r^2-s^2) = (u-r-s)^2 by ring,
    Real.sqrt_sq (by linarith)]

theorem total (hr : 0 < r) (hs : 0 < s) (hu : u ∈ triangle r s) :
    energy r s (cosine r s u) = u := by
  rw [energy,back hr hs hu]
  ring

theorem image (hr : 0 < r) (hs : 0 < s) :
    cosine r s '' triangle r s = Ioo (-1:ℝ) 1 := by
  ext c
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact angle hr hs hu
  · intro hc
    refine ⟨_,in_triangle hr hs hc,?_⟩
    rw [cosine,energy,show r+s+recoil r s c-r-s = recoil r s c by ring,
      recoil_sq hr hs hc,div_eq_iff (by positivity)]
    ring

theorem derivative (r s u : ℝ) : HasDerivAt (cosine r s) (jacobian r s u) u := by
  unfold cosine jacobian
  convert (((((hasDerivAt_id' u).sub_const r).sub_const s).pow 2).sub_const (r^2)
    |>.sub_const (s^2) |>.div_const (2*r*s)) using 1
  all_goals try rfl
  norm_num [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Radial shell normalizations after eliminating the third spatial
momentum, with the common four-momentum delta prefactor restored. -/
def radial (r s c : ℝ) :=
  (2*π)^4 * r^2 * s^2 * one r * one s * one (recoil r s c)

theorem cancel (hr : 0 < r) (hs : 0 < s) (hu : u ∈ triangle r s) :
    |jacobian r s u| * radial r s (cosine r s u) = 1 / (8*(2*π)^5) := by
  have hp : 0 < u-r-s := by obtain ⟨a,b,_⟩ := hu; linarith
  rw [jacobian,abs_of_pos (by positivity),radial,back hr hs hu]
  unfold one
  field_simp
  norm_num

def integrand (G m ε r s c : ℝ) :=
  if energy r s c ∈ Ioo m (m+ε) then
    radial r s c * squared G m (electron s c) (anti r) (muonNu r s c)
  else 0

theorem transform (G : ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∫ c in Ioo (-1:ℝ) 1, integrand G m ε r s c) =
      ∫ u in Ioo m (m+ε), (triangle r s).indicator
        (fun t => weight G m r t / (8*(2*π)^5)) u := by
  have hi : InjOn (cosine r s) (triangle r s) :=
    fun u hu v hv h => (total hr hs hu).symm.trans ((congrArg (energy r s) h).trans (total hr hs hv))
  rw [← image hr hs,integral_image_eq_integral_abs_deriv_smul (measurable r s)
    (fun u _ => (derivative r s u).hasDerivWithinAt) hi,setIntegral_indicator (measurable r s),
    inter_comm,← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun (measurable r s)
  intro u hu
  simp only [integrand,total hr hs hu,Set.indicator,smul_eq_mul]
  split_ifs
  · rw [angular G hm hr hs (angle hr hs hu),total hr hs hu,← mul_assoc,cancel hr hs hu]
    ring
  · rw [mul_zero]

end
end Theory.MuonDecay
