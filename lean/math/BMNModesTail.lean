import math.BMNModesMixing
import math.BMNString

/-!
# The high-mode tail of the first correction to a pair state
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Filter Topology

theorem frequency_strict {g : ℝ} (hg : 0 < g) :
    StrictMono (frequency g) := by
  intro i j hij
  have h := energy_strict hg hij
  unfold bulkEnergy at h
  linarith

theorem frequency_grows {g : ℝ} (hg : 0 < g) :
    Tendsto (frequency g) atTop atTop := by
  apply tendsto_sqrt_atTop.comp
  exact tendsto_atTop_add_const_left atTop 1
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hg)

theorem numerator {g : ℝ} (hg : 0 ≤ g) (m n : ℕ) :
    g*((m:ℝ)^2+n^2+2*g*m^2*n^2) =
    frequency g m^2*(2*frequency g n^2-1) - frequency g n^2 := by
  rw [square_frequency hg,square_frequency hg]
  ring

def kernel (w d x : ℝ) :=
  (2*w^2-1-w^2*x^2)/(√2*d*w*(1-w*x))

theorem mixing_formula {g : ℝ} (hg : 0 < g) {m n : ℕ} (h : n < m) :
    mixing g m n = kernel (frequency g n) (size n) (frequency g m)⁻¹ := by
  have a : 0 < frequency g m := frequency_pos hg.le _
  have b : 0 < frequency g n := frequency_pos hg.le _
  have c : frequency g n < frequency g m := frequency_strict hg h
  have d := size_pos n
  have l : size m = √2 := by
    simp [size,multiplicity,show m ≠ 0 by omega]
  have e : 0 < 1-frequency g n*(frequency g m)⁻¹ := by
    rw [← div_eq_mul_inv,sub_pos,div_lt_one a]
    exact c
  rw [mixing,amplitude_formula hg.le,mul_assoc (-2:ℝ) g,numerator hg.le,l,
    bulkEnergy,bulkEnergy,kernel]
  have r : 2*frequency g n - 2*frequency g m ≠ 0 := by linarith
  have u := sub_ne_zero.mpr c.ne
  have v := sub_ne_zero.mpr c.ne'
  field_simp
  ring

def tail (g : ℝ) (n : ℕ) := (1+2*g*(n:ℝ)^2)/(√2*size n*frequency g n)

theorem tail_pos {g : ℝ} (hg : 0 < g) (n : ℕ) : 0 < tail g n := by
  have a := size_pos n
  have b := frequency_pos hg.le n
  unfold tail
  positivity

theorem mixing_limit {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (fun m => mixing g m n) atTop (𝓝 (tail g n)) := by
  have a := size_pos n
  have b := frequency_pos hg.le n
  have c : ContinuousAt (kernel (frequency g n) (size n)) 0 := by
    unfold kernel
    fun_prop (disch := simp only [mul_zero,sub_zero,mul_one]; positivity)
  have d : kernel (frequency g n) (size n) 0 = tail g n := by
    unfold kernel tail
    rw [square_frequency hg.le]
    ring
  rw [← d]
  apply (c.tendsto.comp (tendsto_inv_atTop_zero.comp (frequency_grows hg))).congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  exact (mixing_formula hg hm).symm


theorem not_square_summable {g : ℝ} (hg : 0 < g) (n : ℕ) :
    ¬ Summable (fun m => mixing g m n ^ 2) := by
  intro h
  have e := tendsto_nhds_unique ((mixing_limit hg n).pow 2) h.tendsto_atTop_zero
  exact (pow_ne_zero 2 (tail_pos hg n).ne') e

/-- Differentiating the pair equation about the unperturbed nth pair
would require these equations. The energy derivative b is unrestricted. -/
def Linearized (g : ℝ) (n : ℕ) (b : ℝ) (v : ℕ → ℂ) :=
  ∀ m, (bulkEnergy g m:ℂ)*v m + transition g m n =
    (bulkEnergy g n:ℂ)*v m + (if m = n then (b:ℂ) else 0)

theorem forced {g b : ℝ} (hg : 0 < g) {m n : ℕ} (hm : n < m) {v : ℕ → ℂ}
    (h : Linearized g n b v) : v m = (mixing g m n:ℂ) := by
  have a := h m
  rw [ite_eq_right (Ne.symm hm.ne),add_zero] at a
  have d := sub_ne_zero.mpr (energy_strict hg hm).ne
  rw [mixing,Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr d),Complex.ofReal_sub]
  linear_combination -a

theorem no_vector {g : ℝ} (hg : 0 < g) (n : ℕ) (b : ℝ) (v : ℕ → ℂ)
    (h : Linearized g n b v) : ¬ Summable (fun i => ‖v i‖^2) := by
  intro s
  have l : Tendsto (fun i => ‖v i‖^2) atTop (𝓝 (tail g n ^ 2)) := by
    apply ((mixing_limit hg n).pow 2).congr'
    filter_upwards [eventually_gt_atTop n] with i hi
    rw [forced hg hi h,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (pow_ne_zero 2 (tail_pos hg n).ne') (tendsto_nhds_unique l s.tendsto_atTop_zero)

end
end Theory.PlaneWave.Modes
