import math.FiniteEdge

/-!
# Independent imaginary depths and simultaneous cutoff removal

Shift the function by the part of each imaginary displacement left
over after removing a common positive depth. Uniform testing bounds
are then independent of all ratios between the depths.
-/
namespace Theory.FiniteCutoff
open FiniteTube FiniteEdge
open HeatWords (domain)
open SchwartzEdge (pairing)

open TwoTimeLimit (height)
open Set Filter Topology MeasureTheory Complex
noncomputable section

variable {ι : Type} [Fintype ι]

def slide (W : (ι → ℂ) → ℂ) (s : (ι → ℝ)) (z : (ι → ℂ)) := W (z + axis s)
def test (W : (ι → ℂ) → ℂ) (p : Test ι) (s : (ι → ℝ)) := ∫ x, p x * W (embed x + axis s)
def small (s : ι → ℝ) := ∀ i, s i ∈ Icc (0:ℝ) 1

variable {W : (ι → ℂ) → ℂ} {s : ι → ℝ} {r d : ℕ} {B : ℝ}

theorem norm_axis (h : small s) : ‖axis s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simpa [axis,abs_of_nonneg (h i).1] using (h i).2

theorem hol (h : DifferentiableOn ℂ W (domain ι)) (q : small s) :
    DifferentiableOn ℂ (slide W s) (domain ι) := by
  refine h.comp (f := fun z => z + axis s) (by fun_prop) (fun z hz i => ?_)
  change (z i+axis s i).im < 0
  simp only [axis,add_im,mul_I_im,neg_re,ofReal_re]
  exact add_neg_of_neg_of_nonpos (hz i) (neg_nonpos.mpr (q i).1)

theorem move (h : Bound W d B) (p : 0 ≤ B) (q : small s) :
    Bound (slide W s) d (B*2^d) := by
  intro z y hy a u
  have k := h (z + axis s) y hy a (by
    intro i
    simp only [Pi.add_apply,axis,add_im,mul_I_im,neg_re,ofReal_re]
    linarith only [u i,(q i).1])
  rw [mul_assoc,← mul_pow]
  exact k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [norm_add_le z (axis s),norm_axis q,norm_nonneg z]) d) p)
omit [Fintype ι] in
theorem split_time (s : ι → ℝ) (y : ℝ) (x : ι → ℝ) :
    point y x + axis (fun i => s i-y) = embed x + axis s := by
  funext i
  simp [coords,axis,embed]
  ring

theorem residual (s : ι → ℝ) (q : ∀ i, s i ∈ Ioc (0:ℝ) 1) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ small (fun i => s i-y) := by
  have a : axis s ∈ domain ι := by
    intro i
    simp [HeatBoundary.lower,axis,(q i).1]
  obtain ⟨y,t,k,b⟩ := depth a
  refine ⟨y,t,k,fun i => ⟨sub_nonneg.mpr ?_,(sub_le_self _ t.le).trans (q i).2⟩⟩
  simpa [axis] using (b i).le

theorem adjust (W : (ι → ℂ) → ℂ) (p : Test ι) (s : ι → ℝ) (y : ℝ) :
    test W p s = pairing (slice (slide W (fun i => s i-y))) p y := by
  simp only [test,pairing,slice,slide,split_time s y]

variable {F : ℕ → (ι → ℂ) → ℂ} {G : (ι → ℝ) → ℂ}

theorem integrable (h : Family F G r d) (p : Test ι) (s : (ι → ℝ)) (n : ℕ) :
    Integrable (fun x => p x * F n (embed x + axis s)) := by
  obtain ⟨B,_,w⟩ := h.bound
  refine (p.integrable.norm.mul_const (B*height (r*n))).mono'
    (p.continuous.mul ((h.continuous n).comp
      (embed.continuous.add continuous_const))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  change ‖p x * F n (embed x + axis s)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (w n _) (norm_nonneg _)

theorem continuous (h : Family F G r d) (p : Test ι) (n : ℕ) : Continuous (test (F n) p) := by
  obtain ⟨B,b,w⟩ := h.bound
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have o : Continuous (axis (ι := ι)) := by unfold axis; fun_prop
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (integrable h p t n).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (w n _) (norm_nonneg (p x))))
    (p.integrable.norm.mul_const (B*height (r*n))) (Eventually.of_forall fun x =>
      (tendsto_const_nhds.mul (((h.continuous n).comp
        (continuous_const.add o)).tendsto s)))

theorem diagonal (W : (ι → ℂ) → ℂ) (p : Test ι) (y : ℝ) :
    test W p (fun _ => y) = pairing (slice W) p y := by
  have j (x : ι → ℝ) : embed x + axis (fun _ => y) = point y x := by
    funext i
    simp [coords,axis,embed,sub_eq_add_neg]
  simp only [test,pairing,slice,j]

def approach (ι : Type) := 𝓝[{s : ι → ℝ | ∀ i, 0 < s i}] 0
omit [Fintype ι] in
theorem diag_tendsto : Tendsto (fun y : ℝ => fun _ : ι => y) (𝓝[>] 0) (𝓝 (0:ι → ℝ)) :=
  tendsto_pi_nhds.mpr fun _ => tendsto_id.mono_left nhdsWithin_le_nhds

theorem small_near : ∀ᶠ s in 𝓝 (0:ι → ℝ), ∀ i, s i < 1 :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto (0:ι → ℝ)).eventually_lt_const
    zero_lt_one

end
end Theory.FiniteCutoff
