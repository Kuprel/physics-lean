import math.TraceSmearing
import math.HalfPlaneLaplace

/-!
# Decay at a point from energy estimates on arbitrary smooth smearings

A large-time bound on a difference of two approximations costs only the
same difference at time one. This removes both the cutoff and the
vacuum term without assuming exponential decay.
-/
namespace Theory.TraceHeat
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped SchwartzMap

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {r t m : ℝ}

omit [IsFiniteMeasure ν] in
theorem value_nonneg (ν : Measure ℝ) (r : ℝ) : 0 ≤ value ν r :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem retreat (p : ∀ᵐ E ∂ν, 0 ≤ E) (s : ∀ᵐ E ∂ν, m ≤ E) (a : 0 ≤ r) (b : r ≤ t) :
    value ν t ≤ Real.exp (-m * (t-r)) * value ν r := by
  unfold value
  rw [← integral_const_mul]
  refine integral_mono_ae (finite p (a.trans b)) ((finite p a).const_mul _) ?_
  filter_upwards [s] with E e
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b)]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def reading (K : ℝ → X × X → ℝ) (f : 𝓢(X,ℝ)) (r : ℝ) := pair (K r) f f

structure Data (K : ℝ → X × X → ℝ) (m : ℝ) : Prop where
  regular : ∀ r, 0 < r → Bounded (K r)
  spectrum : ∀ f : 𝓢(X,ℝ), ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
    (∀ᵐ E ∂ν, 0 < E) ∧ (∀ᵐ E ∂ν, m ≤ E) ∧ ∀ r, 0 < r → reading K f r = value ν r

variable {K : ℝ → X × X → ℝ} (h : Data K m)
include h

theorem Data.nonneg (f : 𝓢(X,ℝ)) (p : 0 < r) : 0 ≤ reading K f r := by
  obtain ⟨ν,_,_,_,e⟩ := h.spectrum f
  rw [e _ p]
  exact value_nonneg _ _

theorem Data.decay (f : 𝓢(X,ℝ)) (p : 0 < r) (b : r ≤ t) :
    reading K f t ≤ Real.exp (-m * (t-r)) * reading K f r := by
  obtain ⟨ν,i,u,s,e⟩ := h.spectrum f
  rw [e _ p,e _ (p.trans_le b)]
  exact retreat (u.mono fun _ v => v.le) s p.le b

theorem Data.anti (f : 𝓢(X,ℝ)) (p : 0 < r) (b : r ≤ t) :
    reading K f t ≤ reading K f r := by
  obtain ⟨ν,i,u,_,e⟩ := h.spectrum f
  rw [e _ p,e _ (p.trans_le b)]
  have g := u.mono fun _ v => v.le
  simpa using retreat g g p.le b

theorem Data.vanishes (f : 𝓢(X,ℝ)) : Tendsto (reading K f) atTop (𝓝 0) := by
  obtain ⟨ν,i,u,_,e⟩ := h.spectrum f
  apply (TraceHeat.vanishes u).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (e r hr).symm

theorem Data.compare (f g : 𝓢(X,ℝ)) (p : 1 ≤ r) :
    reading K f r ≤ 2 * reading K g r + 2 * reading K (f-g) 1 := by
  have a := zero_lt_one.trans_le p
  have c := h.nonneg (f-g-g) a
  have d := h.anti (f-g) zero_lt_one p
  have u := h.regular r a
  have j : reading K (f-g-g) r = 2 * reading K g r + 2 * reading K (f-g) r - reading K f r := by
    unfold reading
    have x := u.diff (f-g) g
    have y := u.diff (f-g) (-g)
    rw [sub_neg_eq_add,sub_add_cancel] at y
    have k (a b : 𝓢(X,ℝ)) : pair (K r) (-a) b = -pair (K r) a b := by
      rw [pair,pair,← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      change K r z * (-a z.1 * b z.2) = _
      ring
    have l (a b : 𝓢(X,ℝ)) : pair (K r) a (-b) = -pair (K r) a b := by
      rw [pair,pair,← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      change K r z * (a z.1 * -b z.2) = _
      ring
    rw [k,k,l,l] at y
    linarith only [x,y]
  linarith only [j,c,d]

theorem Data.at_point (x : X) (p : 0 < r) : 0 ≤ K r (x,x) :=
  ge_of_tendsto' (sharp (h.regular _ p) x x) fun n => h.nonneg (probe x n) p

theorem Data.point_decay (x : X) (p : 0 < r) (b : r ≤ t) :
    K t (x,x) ≤ Real.exp (-m * (t-r)) * K r (x,x) :=
  le_of_tendsto_of_tendsto' (sharp (h.regular _ (p.trans_le b)) x x)
    ((sharp (h.regular _ p) x x).const_mul _) fun n => h.decay (probe x n) p b

end
end Theory.TraceHeat
