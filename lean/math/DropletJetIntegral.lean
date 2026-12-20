import math.DropletJetBounds

/-!
# Differentiation of every horizontal mode

For fixed positive height the derivative bounds are uniform in
both horizontal coordinates. The estimates apply to complex data,
including transition densities.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Complex

def values (k : ℕ) (a b y : ℝ) (z : ℂ) := jet k (a-z.re) (b-z.im) y
def horizontal (k : ℕ) (a b y : ℝ) (z : ℂ) :=
  slope k 1 (a-z.re) (a-z.re) (b-z.im) y
def lateral (k : ℕ) (a b y : ℝ) (z : ℂ) :=
  slope k I (b-z.im) (a-z.re) (b-z.im) y

def layer (k : ℕ) (f : ℂ → ℂ) (a b y : ℝ) := ∫ z, values k a b y z * f z

variable {f : ℂ → ℂ} {y : ℝ}

private theorem bounded_mul (hf : Integrable f) {F : ℂ → ℂ} {c : ℝ} (m : Measurable F)
    (h : ∀ z, ‖F z‖ ≤ c) : Integrable (fun z => F z * f z) := by
  refine (hf.norm.const_mul c).mono'
    (m.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

theorem layer_integrable (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    Integrable (fun z => values k a b y z * f z) := by
  refine bounded_mul hf ?_ (fun _ => jet_bound k hy _ _)
  unfold values jet ray base offset den
  fun_prop

private theorem differentiate (hf : Integrable f) {F G : ℝ → ℂ → ℂ} (t : ℝ) {c : ℝ}
    (p : ∀ x, Integrable (fun z => F x z * f z))
    (m : Measurable (G t)) (u : ∀ x z, ‖G x z‖ ≤ c)
    (e : ∀ x z, HasDerivAt (fun s => F s z) (G x z) x) :
    Integrable (fun z => G t z * f z) ∧
    HasDerivAt (fun s => ∫ z, F s z * f z) (∫ z, G t z * f z) t := by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => F s z * f z) (F' := fun s z => G s z * f z)
    (univ_mem : Set.univ ∈ 𝓝 t)
    (.of_forall fun s => (p s).aestronglyMeasurable) (p t)
    (m.aestronglyMeasurable.mul hf.aestronglyMeasurable) _ (hf.norm.const_mul c)
  · exact ae_of_all _ fun z s _ => (e s z).mul_const _
  exact ae_of_all _ fun z s _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (u s z) (norm_nonneg _)

theorem layer_x (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    Integrable (fun z => horizontal k a b y z * f z) ∧
    HasDerivAt (fun t => layer k f t b y) (∫ z, horizontal k a b y z * f z) a := by
  refine differentiate hf (F := fun t => values k t b y) (G := fun t => horizontal k t b y)
    a (c := majorSlope k y) (fun t => layer_integrable hf k t b hy) ?_ ?_ ?_
  · unfold horizontal slope ray offset base den
    fun_prop
  · exact fun _ _ => slope_bound k hy norm_one (cross_le _ _ _)
  intro t z
  simpa only [one_smul] using! (jet_x k (t-z.re) (b-z.im) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.re)

theorem layer_b (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    Integrable (fun z => lateral k a b y z * f z) ∧
    HasDerivAt (fun t => layer k f a t y) (∫ z, lateral k a b y z * f z) b := by
  refine differentiate hf (F := fun t => values k a t y) (G := fun t => lateral k a t y)
    b (c := majorSlope k y) (fun t => layer_integrable hf k a t hy) ?_ ?_ ?_
  · unfold lateral slope ray offset base den
    fun_prop
  · intro t z
    apply slope_bound k hy norm_I
    rw [den_flip]
    exact cross_le _ _ _
  intro t z
  simpa only [one_smul] using! (jet_b k (a-z.re) (t-z.im) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.im)

end
end Theory.Droplet.Multipole
