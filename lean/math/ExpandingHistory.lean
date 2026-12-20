import math.HolographyBenchmarks

/-!
# Existence throughout the parameter box

Use the time of flight as a coordinate. Continuing the positive speed
by holding it fixed outside [1,2] gives a strictly increasing coordinate
on the whole line. Its inverse stays in [1,2] on the observation interval.
This construction also supplies derivatives at the endpoints.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Filter Real

def clip (a b t : ℝ) := max a (min t b)

theorem clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩

theorem clip_eq {a b t : ℝ} (h : t ∈ Icc a b) : clip a b t = t := by
  rw [clip,min_eq_left h.2,max_eq_right h.1]

theorem clip_cont (a b : ℝ) : Continuous (clip a b) := by unfold clip; fun_prop

theorem fundamental {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    HasDerivAt (fun t => ∫ s in x..t, f s) (f y) y :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem difference {f g : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (r : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ Icc x y, f y-f x = g t*(y-x) := by
  rcases h.eq_or_lt with e|e
  · subst y
    exact ⟨x,⟨le_rfl,le_rfl⟩,by ring⟩
  obtain ⟨t,ht,w⟩ := exists_hasDerivAt_eq_slope f g e
    (fun s hs => (r s hs).continuousAt.continuousWithinAt)
    (fun s hs => r s (Ioo_subset_Icc_self hs))
  exact ⟨t,Ioo_subset_Icc_self ht,((eq_div_iff (sub_pos.mpr e).ne').mp w).symm⟩

theorem same {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (z : f 0 = g 0)
    (h : ∀ s ∈ Icc 0 t, ∃ r, HasDerivAt f r s ∧ HasDerivAt g r s) : f t = g t := by
  have v (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun x => f x-g x) 0 s := by
    obtain ⟨r,a,b⟩ := h s hs
    simpa only [sub_self] using a.fun_sub b
  obtain ⟨_,_,e⟩ := difference ht v
  linarith

variable (p : Parameters)

theorem square_bounds {x : ℝ} (u : x ∈ Icc (1:ℝ) 2) : p.speedSq x ∈ Icc (1/4:ℝ) 4 := by
  have a := p.matter
  have b := abs_le.mp p.vacuum
  have c := abs_le.mp p.curvature
  have x₀ : 0 ≤ x := zero_le_one.trans u.1
  have x₂ : x^2 ≤ 4 := by nlinarith [u.2]
  have x₄ : x^4 ≤ 16 := by nlinarith [sq_nonneg x]
  have l := mul_le_mul_of_nonneg_right b.1 (pow_nonneg x₀ 4)
  have r := mul_le_mul_of_nonneg_right b.2 (pow_nonneg x₀ 4)
  have j := mul_le_mul_of_nonneg_right c.1 (sq_nonneg x)
  have k := mul_le_mul_of_nonneg_right c.2 (sq_nonneg x)
  unfold Parameters.speedSq
  constructor <;> nlinarith [a.1,a.2,u.1,u.2]

def speed (x : ℝ) := √(p.speedSq (clip 1 2 x))

theorem speed_range (x : ℝ) : speed p x ∈ Icc (1/2:ℝ) 2 := by
  have h := square_bounds p (clip_mem (by norm_num : (1:ℝ) ≤ 2) x)
  have k := sq_sqrt (by linarith [h.1] : 0 ≤ p.speedSq (clip 1 2 x))
  unfold speed
  constructor <;> nlinarith [sqrt_nonneg (p.speedSq (clip 1 2 x)),h.1,h.2]

theorem speed_pos (x : ℝ) : 0 < speed p x := by linarith [(speed_range p x).1]

theorem speed_cont : Continuous (speed p) := by unfold speed Parameters.speedSq clip; fun_prop

theorem speed_eq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : speed p x = √(p.speedSq x) := by
  rw [speed,clip_eq hx]

theorem speed_sq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : speed p x ^ 2 = p.speedSq x := by
  rw [speed_eq p hx,sq_sqrt (by linarith [(square_bounds p hx).1])]

def flight (x : ℝ) := ∫ s in (1:ℝ)..x, (speed p s)⁻¹

theorem dflight (x : ℝ) : HasDerivAt (flight p) (speed p x)⁻¹ x :=
  fundamental ((speed_cont p).inv₀ (fun t => (speed_pos p t).ne')) 1 x

theorem start : flight p 1 = 0 := by simp [flight]

theorem growth {x y : ℝ} (h : x ≤ y) : (y-x)/2 ≤ flight p y - flight p x := by
  obtain ⟨s,_,q⟩ := difference h (fun t _ => dflight p t)
  have u : (1:ℝ)/2 ≤ (speed p s)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by norm_num) (speed_pos p s)]
    linarith [(speed_range p s).2]
  rw [q]
  linarith [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]

theorem increasing : StrictMono (flight p) := by
  intro a b h
  linarith [growth p h.le]

theorem onto : Function.Surjective (flight p) := by
  intro y
  have h : 1-2*|y| ≤ (1:ℝ) := by linarith [abs_nonneg y]
  have k : 1 ≤ 1+2*|y| := by linarith [abs_nonneg y]
  have c : Continuous (flight p) := continuous_iff_continuousAt.mpr
    (fun x => (dflight p x).continuousAt)
  have u : y ∈ Icc (flight p (1-2*|y|)) (flight p (1+2*|y|)) :=
    ⟨by linarith [growth p h,start p,neg_abs_le y],by linarith [growth p k,start p,le_abs_self y]⟩
  obtain ⟨x,_,a⟩ := intermediate_value_Icc (h.trans k) c.continuousOn u
  exact ⟨x,a⟩

def origin : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (flight p) (increasing p) (onto p)

def scale (t : ℝ) := (origin p).symm t

theorem scale_cont : Continuous (scale p) := (origin p).symm.toHomeomorph.continuous

theorem at_scale (t : ℝ) : flight p (scale p t) = t := (origin p).apply_symm_apply _

theorem scale_start : scale p 0 = 1 := (increasing p).injective ((at_scale p 0).trans (start p).symm)

theorem dscale (t : ℝ) : HasDerivAt (scale p) (speed p (scale p t)) t := by
  have k := HasDerivAt.of_local_left_inverse ((scale_cont p).continuousAt (x := t))
    (dflight p (scale p t)) (inv_ne_zero (speed_pos p _).ne') (Eventually.of_forall (at_scale p))
  rwa [inv_inv] at k

theorem scale_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/4)) : scale p t ∈ Icc 1 2 := by
  have z : 1 ≤ scale p t := (increasing p).le_iff_le.mp (by rw [start,at_scale]; exact ht.1)
  exact ⟨z,by linarith [growth p z,at_scale p t,start p,ht.2]⟩

def model : History p where
  a := scale p
  τ t := ∫ x in (0:ℝ)..t, scale p x
  start := ⟨scale_start p,by simp⟩
  evolves t ht := ⟨scale_range p ht, by rw [← speed_eq p (scale_range p ht)]; exact dscale p t,
    fundamental (scale_cont p) 0 t⟩

end
end Theory.ExpandingHistory
