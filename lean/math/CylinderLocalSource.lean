import math.CylinderConcentration
import math.CylinderSinglet
import math.QuadraticLocalRank

/-!
# Smooth compact currents on ℝ × S³

The spatial dependence need not tend to a constant as the pulse shrinks.
The packet parameter stays in the open disk. At a nonzero parameter the
one-particle states separate distinct directions. The scalar coefficient
of the drive extends smoothly to ℝ × ℍ and has shrinking support there.
-/
namespace Theory.Cylinder.LocalSource
noncomputable section
set_option autoImplicit false
open Singlet QuadraticWords PairRemoval PacketLocalization EuclideanWord.SU2Haar
open EventGeometry.Feedback MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Quaternion ContDiff

variable {z : ℂ} (hz : ‖z‖ < 1)

def point (y : Sphere) : Point := (0,⟨z,hz,y⟩)

theorem two_point (y w : Sphere) :
    ⟪Singlet.field (point hz y),Singlet.field (point hz w)⟫_ℂ =
      (1-2*(conj z*z)*cosine y w + (conj z*z)^2)⁻¹ := by
  rw [propagation]
  simp only [point,drift_zero]
  simp [phase,kernel,ratio]

theorem size (y : Sphere) :
    ‖Singlet.field (point hz y)‖^2 = ((1-‖z‖^2)^2)⁻¹ := by
  have e := two_point hz y y
  rw [cosine_self,Complex.ofReal_one,mul_one,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,e]
  simp only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
  congr 1
  ring

theorem point_ne (y : Sphere) : Singlet.field (point hz y) ≠ 0 := by
  intro h
  apply nonzero (point hz y) (point hz y)
  rw [h,inner_zero_left]

theorem distinguishes (b : z ≠ 0) : Function.Injective (fun y => Singlet.field (point hz y)) := by
  intro y w e
  have h := congrArg (fun v => ⟪Singlet.field (point hz y),v⟫_ℂ) e
  simp only [two_point,cosine_self,Complex.ofReal_one,mul_one,inv_inj,add_left_inj,sub_right_inj] at h
  have d : cosine y w = 1 := by
    have k : (2:ℂ) * (conj z*z) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (by simpa using b) b)
    have p := mul_left_cancel₀ k (h.symm.trans (mul_one _).symm)
    exact_mod_cast p
  have g : ‖(y:ℍ) - (w:ℍ)‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
    change cosine y y - cosine y w - (cosine w y - cosine w w) = _
    rw [cosine_comm w y,cosine_self,cosine_self,d]
    ring
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp g)))

theorem directions : Continuous (fun y => Singlet.field (point hz y)) := by
  rw [continuous_iff_continuousAt]
  intro w
  have q : Continuous (fun y => ⟪Singlet.field (point hz w),Singlet.field (point hz y)⟫_ℂ) := by
    simp_rw [two_point]
    apply Continuous.inv₀ _ (fun y => denominator_ne (point hz w).2 (point hz y).2)
    change Continuous (fun y => 1-2*(conj z*z)*↑(cosine w y) + (conj z*z)^2)
    have m : Continuous (fun y => (cosine w y:ℂ)) :=
      Complex.continuous_ofReal.comp (cosine_cont w)
    fun_prop
  have e : Continuous (fun y => dist (Singlet.field (point hz y)) (Singlet.field (point hz w))) := by
    simp only [dist_eq_norm,norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,inner_sub_right]
    have k : Continuous (fun y => ⟪Singlet.field (point hz y),Singlet.field (point hz y)⟫_ℂ) := by
      simp_rw [two_point,cosine_self]
      exact continuous_const
    have l : Continuous (fun y => ⟪Singlet.field (point hz y),Singlet.field (point hz w)⟫_ℂ) := by
      simp_rw [← inner_conj_symm _ (Singlet.field (point hz w))]
      exact q.star
    exact (Complex.continuous_re.comp ((k.sub q).sub (l.sub continuous_const))).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa using e.tendsto w

def legs (y : Sphere) := twice (point hz y)

theorem packets : ∀ j, Continuous fun y => Singlet.field (legs hz y j) :=
  fun _ => directions hz

variable (a : Sphere) (u : ℝ) {d : ℕ → ℝ} (p : ∀ n, 0 < d n)

def current (n : ℕ) :=
  localPulse (packets hz) (angular a) (point hz a) u p n

def extension (n : ℕ) (v : ℝ × ℍ) : ℂ :=
  (ambient a n v.2 : ℂ) *
    (((squeeze (point hz a)).kick u).compress (p n)).profile.val v.1 (0 : Fin 1)

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (extension hz a u p n) :=
  (Complex.ofRealCLM.contDiff.comp ((ambient_smooth a n).comp contDiff_snd)).mul
    ((contDiff_pi.mp (((squeeze (point hz a)).kick u).compress (p n)).profile.property.1 (0 : Fin 1)).comp
      contDiff_fst)

theorem agrees (n : ℕ) (s : ℝ) (y : Sphere) :
    extension hz a u p n (s,y) = (current hz a u p n).current s y := by
  rw [extension,ambient_agrees]
  change _ = ∑ j : Fin 1, ((angular a).val n y:ℂ) *
    (((squeeze (point hz a)).kick u).compress (p n)).profile.val s j
  rw [Fin.sum_univ_one]

theorem support (n : ℕ) (v : ℝ × ℍ) (h : d n * 2 ≤ |v.1| ∨ radius n ≤ dist v.2 (a:ℍ)) :
    extension hz a u p n v = 0 := by
  rcases h with q|q
  · rw [extension,((squeeze (point hz a)).kick u).cover_smaller
      ((squeeze (point hz a)).support u) (p n) _ q]
    exact mul_zero _
  rw [extension,ambient_support a n _ q,Complex.ofReal_zero,zero_mul]

theorem compact (n : ℕ) : HasCompactSupport (extension hz a u p n) := by
  apply HasCompactSupport.intro
    ((isCompact_Icc (a := -(d n * 2)) (b := d n * 2)).prod
      (isCompact_closedBall (a:ℍ) (radius n)))
  intro v e
  apply support
  by_contra! h
  exact e ⟨abs_le.mp h.1.le,Metric.mem_closedBall.mpr h.2.le⟩

end
end Theory.Cylinder.LocalSource
