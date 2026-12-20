import math.DropletWindow
import math.QuantumDroplet

/-!
# A bounded measurement at each finite height

Smear the occupation with the damped monomial. In oscillator units
the same operator can be read by horizontal derivatives of the
original bulk field at the physical height y / √n.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory MatrixOscillator Real
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : ℂ → H →L[ℂ] H} {y : ℝ}

def instrument (A : ℂ → H →L[ℂ] H) (k : ℕ) (y : ℝ) :=
  π⁻¹ • ∫ z, window k y z • A z

theorem measurable_window (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (k : ℕ) (hy : 0 < y) :
    Integrable (fun z => window k y z • A z) := by
  refine (window_integrable k hy).norm.mono'
    ((window_continuous k hy).smul hc).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb z)

theorem instrument_bound (hb : ∀ z, ‖A z‖ ≤ 1) (k : ℕ) (hy : 0 < y) :
    ‖instrument A k y‖ ≤ size k y := by
  rw [instrument,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pi_pos),
    ← div_eq_inv_mul,div_le_iff₀ pi_pos,← kernel_mass 0 hy,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((kernel_integrable 0 hy).const_mul _)
    (ae_of_all _ fun z => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb z)).trans (window_bound k hy z)

variable [CompleteSpace H]

theorem instrument_pair (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (k : ℕ) (hy : 0 < y) (u v : H) :
    (π:ℂ) * ⟪u,instrument A k y v⟫_ℂ =
      ∫ z, window k y z * ⟪u,A z v⟫_ℂ := by
  have h := measurable_window hc hb k hy
  have e := (ContinuousLinearMap.apply ℂ H v).integrable_comp h
  simp only [ContinuousLinearMap.apply_apply] at e
  rw [instrument,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.ofReal_inv,
    ← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr pi_ne_zero),one_mul,
    ContinuousLinearMap.integral_apply h,← integral_inner e]
  simp only [smul_apply,inner_smul_right]

def chart (n : ℕ) (a b y : ℝ) : Place :=
  ((√(n:ℝ))⁻¹ • (⟨a,b⟩:ℂ), log ((√(n:ℝ))⁻¹ * y))

def sample (n : ℕ) (B : Place → H →L[ℂ] H) (u v : H) : Profile ℂ :=
  fun a b y => ⟪u,B (chart n a b y) v⟫_ℂ

variable (n : ℕ) [NeZero n]

omit [CompleteSpace H] in
theorem rescale_plane (A : ℂ → H →L[ℂ] H) (a b : ℝ) (hy : 0 < y) :
    upper (fun z => A (√(n:ℝ) • z)) (chart n a b y) = surface A a b y := by
  have e : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have t := mul_pos (inv_pos.mpr e) hy
  simp only [upper,chart,Real.exp_log t,surface,rescale _ _ t,rescale _ _ hy]
  simp only [mul_smul,smul_add,smul_inv_smul₀ e.ne']

theorem sampled (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (u v : H) (a b : ℝ) (hy : 0 < y) :
    sample n (upper (fun z => A (√(n:ℝ) • z))) u v a b y =
    surface (fun z => ⟪u,A z v⟫_ℂ) a b y := by
  rw [sample,rescale_plane n _ _ _ hy,surface,extend_pair hc hb _ hy]
  rfl

theorem spin_congr {u v : Profile ℂ} (e : ∀ a b, u a b y = v a b y)
    (k : ℕ) (a b : ℝ) : spin u k a b y = spin v k a b y := by
  induction k generalizing a b with
  | zero => simp only [spin,e]
  | succ k ih => simp only [spin,dx,db,ih]

theorem measure (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1) (u v : H)
    (hf : Integrable (fun z => ⟪u,A z v⟫_ℂ)) (k : ℕ) (hy : 0 < y) :
    reading (sample n (upper (fun z => A (√(n:ℝ) • z))) u v) k y =
      (π:ℂ) * ⟪u,instrument A k y v⟫_ℂ := by
  have e := spin_congr (fun a b => sampled n hc hb u v a b hy) k 0 0
  rw [reading,e,← reading,axis_formula hf k hy,instrument_pair hc hb k hy]
  simp only [window,mul_assoc]

end
end Theory.Droplet.Multipole
