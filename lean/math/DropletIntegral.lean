import math.DropletKernel
import math.DropletBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the planar extension

The input is allowed to take values in a normed space. Its only
regularity assumption here is Bochner integrability.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

abbrev Kernel := ℝ → ℝ → ℝ → ℝ
def entry (K : Kernel) (a b y : ℝ) (z : ℂ) := K (a-z.re) (b-z.im) y
def swap (K : Kernel) (a b y : ℝ) := K b a y

structure Control (K : Kernel) : Prop where
  meas : ∀ {y : ℝ}, 0 < y → ∀ (a b : ℂ → ℝ), Measurable a → Measurable b →
    Measurable (fun z => K (a z) (b z) y)
  bound : ∀ r : ℝ, 0 < r → ∃ c : ℝ, ∀ a b y, r ≤ y → |K a b y| ≤ c

variable {K L : Kernel}

theorem Control.of_rate {c : ℝ} (hc : 0 ≤ c) (m : ℕ)
    (e : ∀ a b {y}, 0 < y → |K a b y| ≤ c / y^m)
    (p : ∀ {y : ℝ}, 0 < y → ∀ (a b : ℂ → ℝ), Measurable a → Measurable b →
      Measurable (fun z => K (a z) (b z) y)) : Control K := by
  refine ⟨p, fun r hr => ⟨c/r^m, fun a b y hy => ?_⟩⟩
  exact (e a b (hr.trans_le hy)).trans (by gcongr)

theorem control_base : Control base :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 1) 2 bound_base (by intros; unfold base den; fun_prop)

theorem control_side : Control side :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 4) 3 bound_side (by intros; unfold side den; fun_prop)

theorem control_side2 : Control side2 :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 28) 4 bound_side2 (by intros; unfold side2 den; fun_prop)

theorem control_height : Control height :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 6) 3 bound_height (by intros; unfold height den; fun_prop)

theorem control_height2 : Control height2 :=
  Control.of_rate (by norm_num : (0:ℝ) ≤ 46) 4 bound_height2 (by intros; unfold height2 den; fun_prop)

theorem Control.swap (h : Control K) : Control (Droplet.swap K) := by
  refine ⟨fun hy a b pa pb => h.meas hy b a pb pa, ?_⟩
  intro r hr
  obtain ⟨c,hc⟩ := h.bound r hr
  exact ⟨c,fun a b => hc b a⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

def integrate (K : Kernel) (f : ℂ → E) (a b y : ℝ) :=
  Real.pi⁻¹ • ∫ z, entry K a b y z • f z

theorem at_point (f : ℂ → E) (x : ℂ) (y : ℝ) :
    integrate base f x.re x.im y = extend f x y := by
  have e (z : ℂ) : entry base x.re x.im y z = kernel x y z := by
    rw [kernel, norm_sub_rev, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    simp only [entry, base, den, sq]
  simp only [integrate, extend, e]

theorem Control.measurable (h : Control K) (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    Measurable (entry K a b y) :=
  h.meas hy (fun z => a-z.re) (fun z => b-z.im) (by fun_prop) (by fun_prop)

theorem Control.integrable (h : Control K) (hf : Integrable f) (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => entry K a b y z • f z) := by
  obtain ⟨c,hc⟩ := h.bound y hy
  refine (hf.norm.const_mul c).mono'
    ((h.measurable a b hy).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc _ _ _ le_rfl) (norm_nonneg _)

theorem parameter (hf : Integrable f) (hk : Control K) (hl : Control L)
    (a b y : ℝ → ℝ) {s : ℝ} (hy : 0 < y s) (cy : ContinuousAt y s)
    (hd : ∀ t, 0 < y t → ∀ z, HasDerivAt (fun r => entry K (a r) (b r) (y r) z)
      (entry L (a t) (b t) (y t) z) t) :
    HasDerivAt (fun r => integrate K f (a r) (b r) (y r))
      (integrate L f (a s) (b s) (y s)) s := by
  obtain ⟨c,hc⟩ := hl.bound (y s / 2) (half_pos hy)
  have hs : {t | y s / 2 < y t} ∈ 𝓝 s := cy (lt_mem_nhds (half_lt_self hy))
  have pos (t : ℝ) (ht : t ∈ {t | y s / 2 < y t}) := (half_pos hy).trans ht
  let F (k : Kernel) (t : ℝ) (z : ℂ) := entry k (a t) (b t) (y t) z • f z
  have q := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F K) (F' := F L) hs
    (eventually_of_mem hs fun t ht => (hk.integrable hf _ _ (pos t ht)).aestronglyMeasurable)
    (hk.integrable hf _ _ hy) (hl.integrable hf _ _ hy).aestronglyMeasurable
    (ae_of_all _ fun z t ht => show ‖F L t z‖ ≤ c * ‖f z‖ from by
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc _ _ _ (le_of_lt ht)) (norm_nonneg _))
    (hf.norm.const_mul c) (ae_of_all _ fun z t ht => (hd t (pos t ht) z).smul_const (f z))
  exact q.2.const_smul Real.pi⁻¹

end
end Theory.Droplet
