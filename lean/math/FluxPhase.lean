import math.FluxCharacterization
import math.FluxSequence

/-!
# Phase covariance and uniqueness of every magnitude

Both the interior position and the direction of the first radius
may vary with the rank. Fixing the charges fixes the magnitudes
already at each rank where the two circles are nested.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open Multipole Filter Topology MeasureTheory

def detected (f : ℂ → ℝ) (s : ℝ) (q : ℕ) (Y : ℝ) :=
  (Real.pi*s)⁻¹ • Multipole.reading (surface (fun z => (f z:ℂ))) q Y

def anchor (a : ℝ) : ℂ := -(Real.sqrt (1-a):ℂ)

theorem anchor_norm {a : ℝ} (ha : a ≤ 1) : ‖anchor a‖^2 = 1-a := by
  rw [anchor,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr ha)]

theorem circle_move {p v : ℂ} (h : ‖p‖ = ‖v‖) : ∃ u : Circle, (u:ℂ)*p = v := by
  by_cases t : p = 0
  · rw [t,norm_zero] at h
    exact ⟨1,by rw [t,mul_zero,norm_eq_zero.mp h.symm]⟩
  have d : ‖v/p‖ = 1 := by rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr t)]
  exact ⟨⟨v/p,by change v/p ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right,d]⟩,div_mul_cancel₀ v t⟩

variable {q : ℕ} {f : ℂ → ℂ} {s a Y : ℝ}

theorem Angular.missing_rotate (a : Angular f q) (u : Circle) (p : ℂ) (s : ℝ) :
    missing f (u*p) s = (u:ℂ)^q * missing f p s := by
  unfold missing
  rw [← rotate_disk u (fun z => f (Real.sqrt s • z + spot s (u*p))),← integral_const_mul]
  have t (z : ℂ) : Real.sqrt s • ((u:ℂ)*z) + spot s (u*p) =
      u * (Real.sqrt s • z + spot s p) := by
    simp only [spot,Complex.real_smul]
    ring
  simp_rw [t,a _ _]

theorem rotation_rule (q : ℕ) (hs : 0 < s) (hy : 0 < Y) (u : Circle) (p : ℂ) :
    response (u*p) q Y s = (u:ℂ)^q * response p q Y s := by
  have a := window_angular q Y
  have c := (window_smooth q hy).continuous
  rw [response_eq _ _ hy,response_eq _ _ hy,split_hole c _ hs,split_hole c _ hs,
    a.missing_rotate,a.moving_rotate]
  simp only [Complex.real_smul]
  ring

theorem fixed_magnitude {g : ℂ → ℝ} (h : Circular s a g) (hs : 0 < s)
    (q : ℕ) (hy : 0 < Y) :
    ‖detected g s q Y‖ = ‖response (anchor a) q Y s‖ := by
  obtain ⟨p,rfl,e,_⟩ := (circular_iff hs).mp h
  have b : a ≤ 1 := by linarith [sq_nonneg ‖p‖]
  have t : ‖anchor a‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [anchor_norm b]; linarith
  obtain ⟨u,rfl⟩ := circle_move t
  change ‖response _ q Y s‖ = _
  rw [rotation_rule _ hs hy,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]

end
end Theory.Droplet.Flux
