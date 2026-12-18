import math.FlatCurvature

/-!
# Expansion equations and the exponential branch
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

/-- A positive expanding solution on a time interval. The entries of
the source are normalized by a common choice of coupling. -/
structure Solution (D : Set ℝ) (L : ℝ) (a H ρ p : ℝ → ℝ) : Prop where
  scale : ∀ t ∈ D, 0 < a t
  rate : ∀ t ∈ D, 0 < H t
  speed : ∀ t ∈ D, HasDerivAt a (a t * H t) t
  regular : ∀ t ∈ D, DifferentiableAt ℝ H t
  equation : ∀ t ∈ D, source (a t) (H t) (deriv H t) L = isotropic (ρ t) (a t^2 * p t)

variable {D : Set ℝ} {L : ℝ} {a H ρ p : ℝ → ℝ}

theorem Solution.equations (s : Solution D L a H ρ p) {t : ℝ} (ht : t ∈ D) :
    3*H t^2 = ρ t + L ∧ 2*deriv H t + 3*H t^2 = L - p t :=
  (components (s.scale t ht)).mp (s.equation t ht)

theorem Solution.continuity (s : Solution D L a H ρ p) {t : ℝ} (ht : t ∈ D) :
    ContinuousAt a t := (s.speed t ht).continuousAt

theorem constancy {f : ℝ → ℝ} (ho : IsOpen D) (hc : IsPreconnected D)
    (h : ∀ t ∈ D, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : f x = f y :=
  ho.is_const_of_deriv_eq_zero hc
    (fun _ ht => (h _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (h _ ht).deriv) hx hy

theorem exponential {h : ℝ} (s : Solution univ L a H ρ p) (he : ∀ t, H t = h) (t : ℝ) :
    a t = a 0 * exp (t*h) := by
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivAt (fun x => log (a x) - x*h) 0 x := by
    have hx := s.scale x (mem_univ x)
    convert! ((s.speed x (mem_univ x)).log hx.ne').sub ((hasDerivAt_id' x).mul_const h) using 1
    rw [he]
    field_simp
    ring
  have hh := constancy isOpen_univ isPreconnected_univ hd (mem_univ t) (mem_univ 0)
  simp only [zero_mul, sub_zero] at hh
  conv_lhs => rw [← exp_log (s.scale t (mem_univ t)), sub_eq_iff_eq_add.mp hh]
  rw [exp_add,exp_log (s.scale 0 (mem_univ _))]

theorem vacuum (s : Solution univ L a H 0 0) (h0 : a 0 = 1) :
    ∀ t, a t = exp (t * √(L/3)) := by
  have he (t : ℝ) : H t = √(L/3) := by
    have h := (s.equations (mem_univ t)).1
    simp only [Pi.zero_apply, zero_add] at h
    rw [show L/3 = H t ^2 by linarith, sqrt_sq (s.rate t (mem_univ _)).le]
  intro t
  rw [exponential s he t, h0, one_mul]

theorem vacuum_solution (hL : 0 < L) :
    Solution univ L (fun t => exp (t * √(L/3))) (fun _ => √(L/3)) 0 0 := by
  have h : 0 < √(L/3) := by positivity
  refine ⟨fun _ _ => exp_pos _, fun _ _ => h, ?_, fun _ _ => differentiableAt_const _, ?_⟩
  · intro t _
    simpa using ((hasDerivAt_id' t).mul_const (√(L/3))).exp
  · intro t _
    apply (components (exp_pos _)).mpr
    simp only [Pi.zero_apply,deriv_const, sq_sqrt (by positivity : 0 ≤ L/3)]
    constructor <;> ring

theorem constant_pressure (s : Solution univ 0 a H ρ p) (hp : ∀ t, p t = -ρ t) :
    0 < H 0 ∧ ∀ t, a t = a 0 * exp (t * H 0) := by
  have k (t : ℝ) (ht : t ∈ (univ : Set ℝ)) : HasDerivAt H 0 t := by
    obtain ⟨e,f⟩ := s.equations ht
    rw [hp] at f
    rw [← show deriv H t = 0 by linarith]
    exact (s.regular t ht).hasDerivAt
  exact ⟨s.rate 0 (mem_univ _), exponential s (fun t =>
    constancy isOpen_univ isPreconnected_univ k (mem_univ t) (mem_univ 0))⟩

end
end Theory.FlatExpansion
