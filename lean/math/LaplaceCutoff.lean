import math.LaplaceTests

/-!
# Reading noncompact exponential functions through compact tests

For time t and cutoff n use the positive part of the difference
between the exponential and a small multiple of the half-time
exponential. The resulting continuous test vanishes outside [-n,n].
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped CompactlySupported Real ENNReal
open CompactlySupportedContinuousMap

theorem integrable_limit {μ : Measure ℝ} {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (i : ∀ n, Integrable (G n) μ) (p : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x)
    (b : ∀ n, (∫ x, G n x ∂μ) ≤ C)
    (e : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (f x))) :
    Integrable f μ := by
  apply integrable_of_tendsto e (fun n => (i n).aestronglyMeasurable)
  refine (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))).ne
  refine liminf_le_of_le (h := fun y a => ?_)
  obtain ⟨n,k⟩ := a.exists
  refine k.trans ?_
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (i n)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (b n)
  exact (p n).mono fun _ x => Real.norm_of_nonneg x

def small (t : Time) (n : ℕ) := Real.exp (-(t.val/2)*n)
def halfTime (t : Time) : Time := ⟨t.val/2,mem_Ioi.mpr (half_pos t.property)⟩

def cost (t : Time) (E : ℝ) := Real.exp (-t.val * |E|)

theorem cost_nonneg (t : Time) (E : ℝ) : 0 ≤ cost t E := (Real.exp_pos _).le

theorem small_limit (t : Time) : Tendsto (small t) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (neg_neg_of_pos (half_pos t.property)))

theorem outside (t : Time) (n : ℕ) (E : ℝ) (p : n ≤ |E|) :
    cost t E ≤ small t n * cost (halfTime t) E := by
  rw [cost,small,cost,← Real.exp_add,Real.exp_le_exp]
  change -t.val * |E| ≤ -(t.val/2)*n + -(t.val/2)*|E|
  linarith [mul_nonneg (show 0 ≤ t.val from le_of_lt t.property) (sub_nonneg.mpr p)]

def compact (t : Time) (n : ℕ) : C_c(ℝ,ℝ) where
  toFun x := max (cost t x - small t n * cost (halfTime t) x) 0
  continuous_toFun := by unfold cost; fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -(n:ℝ)) (b := n))
    intro E h
    have p : n ≤ |E| := le_of_not_gt fun v => h (abs_le.mp v.le)
    exact max_eq_right (sub_nonpos.mpr (outside t n E p))

theorem lower (t : Time) (n : ℕ) (E : ℝ) :
    cost t E - small t n * cost (halfTime t) E ≤ compact t n E := le_max_left _ _

theorem nonneg (t : Time) (n : ℕ) (E : ℝ) : 0 ≤ compact t n E := le_max_right _ _

theorem upper (t : Time) (n : ℕ) (E : ℝ) : compact t n E ≤ cost t E :=
  max_le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (cost_nonneg _ _))) (cost_nonneg _ _)

theorem pointwise (t : Time) (E : ℝ) : Tendsto (fun n => compact t n E) atTop (𝓝 (cost t E)) := by
  have h := ((small_limit t).mul_const (cost (halfTime t) E)).const_sub (cost t E)
  rw [zero_mul,sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => lower t n E) (fun n => upper t n E)

end
end Theory.LaplaceTests
