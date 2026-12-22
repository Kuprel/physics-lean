import math.UniformEdge

/-!
# Interchanging clipping and the real boundary

Displace both arguments by their minimum depth, then absorb the
remaining displacement in the holomorphic function. The tested error
estimate is independent of the ratio of the two depths.
-/
namespace Theory.RealCutoff
open TubeTail TubeEdge SchwartzEdge HeatInsertions TubeGrowth TwoTimeLimit
open Set Filter Topology MeasureTheory Complex
noncomputable section

def offset (s : Times) := euclidean s.1 s.2
def slide (W : Pair → ℂ) (s : Times) (z : Pair) := W (z + offset s)
def test (W : Pair → ℂ) (p : Test) (s : Times) := ∫ x, p x * W (embed x + offset s)
def small (s : Times) := s.1 ∈ Icc (0:ℝ) 1 ∧ s.2 ∈ Icc (0:ℝ) 1

variable {W : Pair → ℂ} {s : Times} {d : ℕ} {B : ℝ}

theorem norm_offset (h : small s) : ‖offset s‖ ≤ 1 := by
  simp only [offset,euclidean,Prod.norm_mk,norm_mul,norm_neg,norm_I,mul_one,
    norm_real,Real.norm_eq_abs,abs_of_nonneg h.1.1,abs_of_nonneg h.2.1]
  exact max_le h.1.2 h.2.2

theorem hol (h : DifferentiableOn ℂ W tube) (q : small s) :
    DifferentiableOn ℂ (slide W s) tube := by
  refine h.comp (f := fun z => z + offset s) (by fun_prop) (fun z hz => ?_)
  change z.1.im < 0 ∧ z.2.im < 0 at hz
  change (z.1+(offset s).1).im < 0 ∧ (z.2+(offset s).2).im < 0
  simp only [offset,euclidean,add_im,mul_I_im,neg_re,ofReal_re]
  constructor <;> linarith only [q.1.1,q.2.1,hz]

theorem move (h : Bound W d B) (p : 0 ≤ B) (q : small s) :
    Bound (slide W s) d (B*2^d) := by
  intro z y hy a u v
  have k := h (z + offset s) y hy a (by
    change y ≤ -(z.1+(offset s).1).im
    simp only [offset,euclidean,add_im,mul_I_im,neg_re,ofReal_re]
    linarith only [u,q.1.1]) (by
    change y ≤ -(z.2+(offset s).2).im
    simp only [offset,euclidean,add_im,mul_I_im,neg_re,ofReal_re]
    linarith only [v,q.2.1])
  rw [mul_assoc,← mul_pow]
  exact k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [norm_add_le z (offset s),norm_offset q,norm_nonneg z]) d) p)

theorem split_time (s : Times) (y : ℝ) (x : Times) :
    point y x + offset (s.1-y,s.2-y) = embed x + offset s := by
  rw [coords]
  ext <;> simp [offset,euclidean,embed] <;> ring

theorem residual (s : Times) (q : small s) :
    small (s.1-min s.1 s.2,s.2-min s.1 s.2) := by
  have t := le_min q.1.1 q.2.1
  exact ⟨⟨sub_nonneg.mpr (min_le_left _ _),(sub_le_self _ t).trans q.1.2⟩,
    ⟨sub_nonneg.mpr (min_le_right _ _),(sub_le_self _ t).trans q.2.2⟩⟩

theorem adjust (W : Pair → ℂ) (p : Test) (s : Times) (y : ℝ) :
    test W p s = pairing (slice (slide W (s.1-y,s.2-y))) p y := by
  simp only [test,pairing,slice,slide,split_time s y]

variable {F : ℕ → Pair → ℂ} {G : ℝ → ℝ → ℂ}

theorem integrable (h : Approx F G) (p : Test) (s : Times) (n : ℕ) :
    Integrable (fun x => p x * F n (embed x + offset s)) := by
  obtain ⟨B,_,w⟩ := h.growth
  refine (p.integrable.norm.mul_const (B*height n)).mono'
    (p.continuous.mul ((h.continuous n).comp
      (embed.continuous.add continuous_const))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  change ‖p x * F n (embed x + offset s)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (w n _) (norm_nonneg _)

theorem test_sub (h : Approx F G) (g : Growth (value F) d) (p : Test) (n : ℕ)
    (q : small s) (u : 0 < s.1) (v : 0 < s.2) :
    test (value F) p s - test (F n) p s = test (fun z => value F z - F n z) p s := by
  obtain ⟨B,b,w⟩ := g
  unfold test
  have j : Integrable (fun x => p x * value F (embed x + offset s)) := by
    let y := min s.1 s.2
    have t := lt_min u v
    have k := (min_le_left s.1 s.2).trans q.1.2
    have l : small (s.1-y,s.2-y) := residual s q
    have m := family (hol (TwoTimeLimit.analytic h) l) (d := d)
      ⟨B*2^d,by positivity,move w b l⟩
    simpa only [slice,slide,split_time s y] using
      SchwartzEdge.integrable m p (show 0 < y from t) k
  simp_rw [mul_sub]
  exact (integral_sub j (integrable h p s n)).symm

theorem continuous (h : Approx F G) (p : Test) (n : ℕ) : Continuous (test (F n) p) := by
  obtain ⟨B,b,w⟩ := h.growth
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have o : Continuous offset := by unfold offset euclidean; fun_prop
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (integrable h p t n).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (w n _) (norm_nonneg (p x))))
    (p.integrable.norm.mul_const (B*height n)) (Eventually.of_forall fun x =>
      (tendsto_const_nhds.mul (((h.continuous n).comp
        (continuous_const.add o)).tendsto s)))

theorem diagonal (W : Pair → ℂ) (p : Test) (y : ℝ) :
    test W p (y,y) = ∫ x : Times, p x * W (x.1-y*I,x.2-y*I) := by
  have j (x : Times) : embed x + offset (y,y) = (x.1-y*I,x.2-y*I) := by
    ext <;> simp [embed,offset,euclidean,sub_eq_add_neg]
  simp only [test,j]

def approach : Filter Times := 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ)

theorem approach_le : approach ≤ 𝓝 (0:Times) := by
  rw [approach,← nhdsWithin_prod_eq]
  exact nhdsWithin_le_nhds

end
end Theory.RealCutoff
