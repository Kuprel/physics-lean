import FromAxioms.ChargeTransport

/-!
# All stationary energy levels on a flux-threaded ring

In the angle coordinate put P = −i d/dθ − b, with b the magnetic
flux in signed flux quanta. The two equations below say g = P f
and P g = λ f. Both the wave and its covariant derivative agree
across the seam. Factoring P² − λ over ℂ handles even λ = 0.
-/
namespace FromAxioms.FluxRing
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Real
open Complex
open ChargedTransport

abbrev Wave := ℝ → ℂ

def Periodic (f : Wave) := Function.Periodic f (2*π)

structure Stationary (b ev : ℝ) (f g : Wave) : Prop where
  nonzero : f ≠ 0
  seam : Periodic f
  seamP : Periodic g
  first : ∀ t, HasDerivAt f (I * (g t + b * f t)) t
  second : ∀ t, HasDerivAt g (I * (ev * f t + b * g t)) t

theorem periodic_frequency {f : Wave} {w : ℂ} (hn : f ≠ 0) (hp : Periodic f)
    (hd : ∀ t, HasDerivAt f (I * w * f t) t) : ∃ n : ℤ, w = n := by
  let r := fun t : ℝ => Complex.exp (-(I*w) * t)
  have hr (t) : HasDerivAt r (r t * (-(I*w))) t := by
    simpa only [ofReal_one,mul_one] using!
      (((hasDerivAt_id' t).ofReal_comp.const_mul (-(I*w))).cexp)
  have he (t) : HasDerivAt (r*f) 0 t := by
    have h := (hr t).mul (hd t)
    rwa [show r t * -(I*w) * f t + r t * (I*w*f t) = 0 by ring] at h
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  change f t ≠ 0 at ht
  have hc := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) (t+2*π) t
  rw [Pi.mul_apply,Pi.mul_apply,hp t] at hc
  have heq := mul_right_cancel₀ ht hc
  unfold r at heq
  rw [ofReal_add,mul_add,Complex.exp_add] at heq
  have hz := (mul_eq_left₀ (Complex.exp_ne_zero _)).mp heq
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hz
  refine ⟨-n,?_⟩
  push_cast at hn ⊢
  apply mul_right_cancel₀ (show (2 * (π:ℂ) * I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  linear_combination -hn

theorem Stationary.integer {b ev : ℝ} {f g : Wave} (h : Stationary b ev f g) :
    ∃ n : ℤ, ev = (n - b)^2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ev:ℂ) (show 0 < 2 by decide)
  by_cases he : (fun t => g t + z*f t) = (0:Wave)
  · have hg (t) : g t = -(z*f t) := eq_neg_of_add_eq_zero_left (congrFun he t)
    have hd (t) : HasDerivAt f (I * (b-z) * f t) t := by
      have ha := h.first t
      rwa [hg,show I * (-(z*f t) + b*f t) = I * (b-z) * f t by ring] at ha
    obtain ⟨n,hn⟩ := periodic_frequency h.nonzero h.seam hd
    refine ⟨n,?_⟩
    apply Complex.ofReal_injective
    push_cast
    rw [← hz,← hn]
    ring
  · have hp : Periodic (fun t => g t + z*f t) := by
      intro t
      simp only [h.seam t,h.seamP t]
    have hd (t) : HasDerivAt (fun s => g s + z*f s) (I * (b+z) * (g t + z*f t)) t := by
      have ha := (h.second t).add ((h.first t).const_mul z)
      rw [← hz,show I*(z^2*f t + b*g t) + z*(I*(g t + b*f t)) =
        I*(b+z)*(g t + z*f t) by ring] at ha
      exact ha
    obtain ⟨n,hn⟩ := periodic_frequency he hp hd
    refine ⟨n,?_⟩
    apply Complex.ofReal_injective
    push_cast
    rw [← hz,← hn]
    ring


def mode (n : ℤ) (t : ℝ) := phase n t
def momentum (n : ℤ) (b t : ℝ) := ((n:ℂ)-b) * mode n t

theorem mode_seam (n : ℤ) : Periodic (mode n) := by
  intro t
  rw [mode,mode,phase_add]
  have he : phase n (2*π) = 1 := by
    unfold phase
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨n,by push_cast; ring⟩
  rw [he,mul_one]

theorem plane_wave (n : ℤ) (b : ℝ) :
    Stationary b (((n:ℝ)-b)^2) (mode n) (momentum n b) := by
  have hd (t) : HasDerivAt (mode n) (mode n t * (I*n)) t := by
    simpa [mode] using! phase_deriv n (hasDerivAt_id' t)
  refine ⟨?_,mode_seam n,?_,?_,?_⟩
  · exact fun he => (phase_ne n 0) (congrFun he 0)
  · intro t
    rw [momentum,momentum,mode_seam n t]
  · intro t
    rw [momentum,show I * (((n:ℂ)-b)*mode n t + b*mode n t) =
      mode n t * (I*n) by ring]
    exact hd t
  · intro t
    push_cast
    rw [momentum,show I * (((n:ℂ)-b)^2 * mode n t + b*(((n:ℂ)-b)*mode n t)) =
      ((n:ℂ)-b) * (mode n t * (I*n)) by ring]
    exact (hd t).const_mul _

theorem eigenvalues (b ev : ℝ) :
    (∃ f g : Wave, Stationary b ev f g) ↔ ∃ n : ℤ, ev = (n-b)^2 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.integer
  · rintro ⟨n,rfl⟩
    exact ⟨_,_,plane_wave n b⟩


end
end FromAxioms.FluxRing
