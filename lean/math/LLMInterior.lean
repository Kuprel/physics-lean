import math.LLMMetric
import math.HusimiBulk

/-!
# Interior regularity and the signed scalar

The finite-rank vacuum profile gives strictly interior values at all
positive heights. Thus the logarithm, square root and divisions in the
metric prescription have their ordinary meanings. The signed scalar
satisfies the same differential equation as the occupation.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Real

variable {y : ℝ} {n : ℕ}

theorem kernel_mass (x : ℂ) (hy : 0 < y) : (∫ z, kernel x y z) = π := by
  have h := rescale (fun _ => (1:ℝ)) x hy
  simp only [extend, smul_eq_mul, mul_one, weight_mass] at h
  exact mul_left_cancel₀ (inv_ne_zero pi_ne_zero) h

theorem kernel_integrable (x : ℂ) (hy : 0 < y) : Integrable (kernel x y) := by
  by_contra h
  exact Real.pi_ne_zero ((kernel_mass x hy).symm.trans (integral_undef h))

theorem interior_data {f : ℂ → ℝ} (hf : Continuous f) (hb : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    {p q : ℂ} (hp : 0 < f p) (hq : f q < 1) (x : ℂ) (hy : 0 < y) :
    extend f x y ∈ Set.Ioo (0:ℝ) 1 := by
  have c := kernel_cont x hy
  have h := kernel_integrable x hy
  have g : Integrable (fun z => kernel x y z * f z) :=
    h.mono' (c.mul hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _ _) (hb z).1)]
      exact mul_le_of_le_one_right (kernel_nonneg _ _ _) (hb z).2)
  have a := integral_pos_of_integrable_nonneg_ne_zero (c.mul hf) g
    (fun z => mul_nonneg (kernel_nonneg _ _ _) (hb z).1) (x := p)
    (mul_pos (kernel_pos _ hy _) hp).ne'
  have b := integral_pos_of_integrable_nonneg_ne_zero (c.sub (c.mul hf)) (h.sub g)
    (fun z => sub_nonneg.mpr (mul_le_of_le_one_right (kernel_nonneg _ _ _) (hb z).2))
    (x := q) (sub_pos.mpr (mul_lt_of_lt_one_right (kernel_pos _ hy _) hq)).ne'
  simp only [Pi.sub_apply, Pi.mul_apply, integral_sub h g, kernel_mass x hy] at b
  simp only [extend, smul_eq_mul]
  exact ⟨mul_pos (inv_pos.mpr pi_pos) a, by
    rw [← div_eq_inv_mul, div_lt_one pi_pos]; exact sub_pos.mp b⟩

theorem scaled_zero (hn : n ≠ 0) : scaled n 0 = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [scaled_eq, norm_zero, zero_pow (by decide : 2 ≠ 0), FermiEdge.occupation, mul_zero]
  exact FermiEdge.cutoff_zero _

theorem scaled_interior (hn : n ≠ 0) (x : ℂ) (hy : 0 < y) :
    extend (scaled n) x y ∈ Set.Ioo (0:ℝ) 1 := by
  have h : scaled n 1 < 1 := by
    open MatrixOscillator in
    exact Husimi.strict ((relative n).smul_mem (unitFactor n) (sea_mem n)).1 (vacuum_norm n)
      (smul_ne_zero (by positivity : √(n:ℝ) ≠ 0) (one_ne_zero : (1:ℂ) ≠ 0))
  exact interior_data (scaled_cont n) (scaled_mem n) (by rw [scaled_zero hn]; norm_num) h x hy

theorem lapse_pos (hy : 0 < y) (u : ℝ) : 0 < lapse y u :=
  mul_pos (by positivity) (cosh_pos _)

def signed (u : Profile ℝ) (a b y : ℝ) := (1/2 : ℝ) - u a b y

theorem Solves.signed {u : Profile ℝ} (h : Solves u) : Solves (Droplet.signed u) := by
  have k : dy (Droplet.signed u) = fun a b y => -dy u a b y := by
    funext a b y
    exact deriv_const_sub (f := u a b) _
  refine ⟨fun a b y hy => (h.x a b y hy).const_sub _, fun a b y hy => (h.b a b y hy).const_sub _,
    fun a b y hy => (h.y a b y hy).const_sub _, ?_, ?_, ?_, ?_⟩
  · intro a b y hy
    simp only [dx, Droplet.signed, deriv_const_sub]
    exact (h.xx a b y hy).neg
  · intro a b y hy
    simp only [db, Droplet.signed, deriv_const_sub]
    exact (h.bb a b y hy).neg
  · intro a b y hy
    rw [k]
    exact (h.yy a b y hy).neg
  · intro a b y hy
    have e := h.equation a b y hy
    rw [k]
    unfold dy at e ⊢
    simp only [dx, db, Droplet.signed, deriv_const_sub, deriv.fun_neg, smul_eq_mul] at e ⊢
    linear_combination -e

theorem vacuum_boundary (n : ℕ) : boundaryValue (surface (scaled n)) = scaled n :=
  recover (scaled_cont n) (C := 1) fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (scaled_mem n z).1]
    exact (scaled_mem n z).2

end
end Theory.Droplet
