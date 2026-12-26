import Mathlib
import math.Irreducible

/-!
# Separated Schwartz tests determine a continuous kernel

One smooth bump per coordinate suffices. The measure may correlate
all coordinates. A nonempty open set only has to have positive mass.
This includes products indexed by an empty type.
-/
namespace Theory.TensorDetermination
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Topology
open scoped SchwartzMap ComplexConjugate ContDiff

variable {I E X : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] (p : X ≃ₜ (I → E))

def test (f : I → 𝓢(E,ℂ)) (x : X) : ℂ := ∏ i, f i (p x i)

theorem localize (x : X) {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ f : I → 𝓢(E,ℂ), ∃ w : X → ℝ, Continuous w ∧ w x = 1 ∧
      (∀ y, 0 ≤ w y) ∧ (∀ y, w y ≠ 0 → y ∈ U) ∧ (∀ y, test p f y = (w y:ℂ)) := by
  have e : p.symm ⁻¹' U ∈ 𝓝 (p x) := p.symm.continuous.continuousAt.preimage_mem_nhds
    (by rw [p.symm_apply_apply]; exact h)
  obtain ⟨r,b,s⟩ := Metric.mem_nhds_iff.mp e
  let d : ∀ i, ContDiffBump (p x i) := fun _ => ⟨r/2,r,half_pos b,half_lt_self b⟩
  let f : I → 𝓢(E,ℂ) := fun i =>
    ((d i).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (d i).contDiff)
  let w := fun y => ∏ i, d i (p y i)
  refine ⟨f,w,continuous_finsetProd _ fun i _ => (d i).continuous.comp
    ((continuous_apply i).comp p.continuous),?_,?_,?_,?_⟩
  · exact Finset.prod_eq_one fun i _ =>
      (d i).one_of_mem_closedBall (mem_closedBall_self (d i).rIn_pos.le)
  · exact fun y => Finset.prod_nonneg fun i _ => (d i).nonneg
  · intro y hy
    have a : p y ∈ ball (p x) r := by
      apply mem_ball.mpr
      apply (dist_pi_lt_iff b).mpr
      intro i
      by_contra! m
      exact hy (Finset.prod_eq_zero (Finset.mem_univ i) ((d i).zero_of_le_dist m))
    simpa using s a
  intro y
  unfold w test
  rw [Complex.ofReal_prod]
  rfl

variable [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

theorem separates {F : X → ℂ} (c : Continuous F)
    (h : ∀ f, Integrable (fun x => F x * test p f x) μ ∧
      (∫ x, F x * test p f x ∂μ) = 0) :
    ∀ x, F x = 0 := by
  intro x
  by_contra b
  let k := conj (F x)
  let U := {y | 0 < (k * F y).re}
  have g : 0 < (k * F x).re := by
    unfold k
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr b
  have op : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul c))
  obtain ⟨f,w,v,e,a,t,l⟩ := localize p x (op.mem_nhds g)
  obtain ⟨i,r⟩ := h f
  let u := fun y => k * (F y * test p f y)
  have j : Integrable u μ := i.const_mul k
  have q : Continuous u := by
    simp only [u,l]
    exact continuous_const.mul (c.mul (Complex.continuous_ofReal.comp v))
  have m (y) : (u y).re = (k * F y).re * w y := by
    simp only [u,l,← mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have n (y) : 0 ≤ (u y).re := by
    rw [m]
    by_cases z : w y = 0
    · simp [z]
    exact mul_nonneg (le_of_lt (t y z)) (a y)
  have h' := integral_pos_of_integrable_nonneg_ne_zero (x := x)
    (Complex.continuous_re.comp q) j.re n (by change (u x).re ≠ 0; rw [m,e,mul_one]; exact g.ne')
  have y : (∫ x, (u x).re ∂μ) = (∫ x, u x ∂μ).re := integral_re j
  have z : (∫ x, u x ∂μ) = 0 := by unfold u; rw [integral_const_mul,r,mul_zero]
  rw [z,Complex.zero_re] at y
  exact h'.ne' y

theorem identify {F G : X → ℂ} (c : Continuous F) (d : Continuous G)
    (i : ∀ f, Integrable (fun x => F x * test p f x) μ)
    (j : ∀ f, Integrable (fun x => G x * test p f x) μ)
    (h : ∀ f, (∫ x, F x * test p f x ∂μ) = ∫ x, G x * test p f x ∂μ) :
    F = G := by
  have z := separates p (μ := μ) (c.sub d) (by
    intro f
    simp only [Pi.sub_apply,sub_mul]
    exact ⟨(i f).sub (j f),by rw [integral_sub (i f) (j f),h,sub_self]⟩)
  exact funext fun x => sub_eq_zero.mp (z x)

end
end Theory.TensorDetermination
