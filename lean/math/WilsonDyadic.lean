import Mathlib
import math.Irreducible

/-!
# From mean square increments to exponential decay in almost every phase

At physical scale τ, compare the value at nτ with the points of a
dyadic grid on [nτ,(n+1)τ]. If every mean square increment is at most
D / 16ⁿ, weighted sums are integrable. For almost every phase, a Lipschitz
bound fills in the grid and gives exponential convergence to a constant
at rate log(2)/τ. Neither the limiting constant nor the Lipschitz bound
needs to be uniform across phases.
-/

set_option autoImplicit false

namespace Theory.WilsonDyadic
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- A dyadic refinement of the nth unit time interval, including both endpoints. -/
def grid (n j : ℕ) : ℝ := n + (j:ℝ)/2^n

theorem grid_left (n : ℕ) : grid n 0 = n := by simp [grid]

theorem grid_right (n : ℕ) : grid n (2^n) = (n+1:ℕ) := by simp [grid]

theorem grid_nonneg (n j : ℕ) : 0 ≤ grid n j := by unfold grid; positivity

theorem nearest {t : ℝ} {n : ℕ} (hl : (n:ℝ) ≤ t) (hu : t ≤ n+1) :
    ∃ j : ℕ, j ≤ 2^n ∧ dist t (grid n j) ≤ (1/2:ℝ)^n := by
  let j := ⌊(t-n)*2^n⌋₊
  have h : 0 ≤ (t-n)*2^n := mul_nonneg (sub_nonneg.mpr hl) (by positivity)
  have lo : (j:ℝ) ≤ (t-n)*2^n := Nat.floor_le h
  have hi : (t-n)*2^n < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have b : (j:ℝ) ≤ 2^n :=
    lo.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨j,by exact_mod_cast b,?_⟩
  rw [Real.dist_eq,grid,one_div,inv_pow,abs_le]
  have a := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr lo
  have u : t-(n:ℝ) < ((j:ℝ)+1)/2^n := (lt_div_iff₀ (by positivity)).mpr hi
  rw [add_div,one_div] at u
  constructor <;> linarith [show (0:ℝ) < ((2:ℝ)^n)⁻¹ by positivity]

def Increment (F : ℝ → ℂ) (n j : ℕ) := ‖F (grid n j) - F n‖

def gridSum (F : ℝ → ℂ) (n : ℕ) : ℝ :=
  4^n * ∑ j ∈ Finset.range (2^n+1), Increment F n j ^ 2

theorem gridSum_nonneg (F : ℝ → ℂ) (n : ℕ) : 0 ≤ gridSum F n := by
  unfold gridSum
  positivity

theorem bounded_grid {F : ℝ → ℂ} (a : BddAbove (range (gridSum F))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j : ℕ, j ≤ 2^n → Increment F n j ≤ B*(1/2:ℝ)^n := by
  obtain ⟨u,hu⟩ := a
  have up : 0 ≤ u := (gridSum_nonneg F 0).trans (hu (mem_range_self 0))
  refine ⟨Real.sqrt u,Real.sqrt_nonneg _,fun n j hj => ?_⟩
  have e : 4^n * Increment F n j ^ 2 ≤ u :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => Increment F n i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (by positivity : (0:ℝ) ≤ 4^n)).trans
        (hu (mem_range_self n))
  rw [one_div,inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul,mul_comm n 2,pow_mul,mul_comm]
  norm_num
  exact e

def LipschitzOrbit (F : ℝ → ℂ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → dist (F t) (F u) ≤ L*dist t u

/-- A finite normalized grid sum controls the entire positive axis. -/
theorem decay {F : ℝ → ℂ} (l : LipschitzOrbit F) (a : BddAbove (range (gridSum F))) :
    ∃ c : ℂ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      ‖F t - c‖ ≤ D * Real.exp (-Real.log 2 * t) := by
  obtain ⟨L,hL,l⟩ := l
  obtain ⟨B,hB,b⟩ := bounded_grid a
  let f := fun n : ℕ => F n
  have d (n : ℕ) : dist (f n) (f (n+1)) ≤ B*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Increment,grid_right] using b n _ le_rfl
  have hg : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hg d)
  refine ⟨c,2*(L+3*B),by positivity,fun t ht => ?_⟩
  let n := ⌊t⌋₊
  have hu : t ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨j,hj,r⟩ := nearest (n := n) (Nat.floor_le ht) hu
  have v := (l t (grid n j) ht (grid_nonneg _ _)).trans (mul_le_mul_of_nonneg_left r hL)
  have w : dist (F (grid n j)) (f n) ≤ B*(1/2:ℝ)^n := by
    rw [dist_eq_norm]
    exact b n j hj
  have u := dist_le_of_le_geometric_of_tendsto _ _ hg d hc n
  have p : (1/2:ℝ)^n ≤ 2 * Real.exp (-Real.log 2 * t) := by
    rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_natCast_mul,
      ← Real.exp_neg,Real.log_exp,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hu (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (F (grid n j)) _).trans ((add_le_add v
    ((dist_triangle _ (f n) _).trans (add_le_add w u))).trans ?_)
  calc
    _ = (L+3*B)*(1/2:ℝ)^n := by ring
    _ ≤ (L+3*B)*(2 * Real.exp (-Real.log 2 * t)) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    _ = _ := by ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem ae_bounded {q : ℕ → X → ℝ} (h : ∀ n, Integrable (q n) μ)
    (p : ∀ n x, 0 ≤ q n x)
    (s : Summable fun n => ∫ x, q n x ∂μ) :
    ∀ᵐ x ∂μ, BddAbove (range fun n => q n x) := by
  have e (n) : eLpNorm (q n) 1 μ = ENNReal.ofReal (∫ x, q n x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (h n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (h n)
      (ae_of_all _ (p n))]
    exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal (p _ _)]
  have b : (∑' n, eLpNorm (q n) 1 μ) ≠ ⊤ := by
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (p n)) s]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl b] with x hx
  simp_rw [Real.norm_of_nonneg (p _ x)] at hx
  exact hx.tendsto_atTop_zero.bddAbove_range

/-- The averaged condition uses only a countable collection of mean
square differences, with no choice of a vacuum phase. -/
def MeanSquare (μ : Measure X) (F : X → ℝ → ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ n j : ℕ, j ≤ 2^n →
    (∫ x, Increment (F x) n j ^ 2 ∂μ) ≤ D * (1/16:ℝ)^n

theorem MeanSquare.grid_bound {F : X → ℝ → ℂ} (h : MeanSquare μ F)
    (i : ∀ n j, Integrable (fun x => Increment (F x) n j ^ 2) μ) :
    ∀ᵐ x ∂μ, BddAbove (range (gridSum (F x))) := by
  obtain ⟨D,p,b⟩ := h
  have ig (n : ℕ) : Integrable (fun x => gridSum (F x) n) μ :=
    (integrable_finsetSum _ (fun j _ => i n j)).const_mul _
  apply ae_bounded (q := fun n x => gridSum (F x) n) ig (fun _ _ => gridSum_nonneg _ _)
  have a (n : ℕ) : (∫ x, gridSum (F x) n ∂μ) ≤ 2*D*(1/2:ℝ)^n := by
    unfold gridSum
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => i n j)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range (2^n+1))
      (fun j hj => b n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      (by positivity : (0:ℝ) ≤ 4^n)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    have e : (2:ℝ)^n+1 ≤ 2*2^n := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e
      (by positivity : 0 ≤ D * (1/16:ℝ)^n)) (by positivity : (0:ℝ) ≤ 4^n)).trans_eq ?_
    calc
      _ = 2 * D * ((4*2*(1/16:ℝ))^n) := by rw [mul_pow,mul_pow]; ring
      _ = _ := by norm_num
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => gridSum_nonneg _ n) a
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)

theorem MeanSquare.ae_decay {F : X → ℝ → ℂ} (h : MeanSquare μ F)
    (i : ∀ n j, Integrable (fun x => Increment (F x) n j ^ 2) μ)
    (l : ∀ x, LipschitzOrbit (F x)) :
    ∀ᵐ x ∂μ, ∃ c : ℂ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      ‖F x t - c‖ ≤ D * Real.exp (-Real.log 2 * t) :=
  (h.grid_bound i).mono fun x hx => decay (l x) hx

open Complex Metric in
theorem lipschitz_of_strip {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (d : ∀ z : ℂ, -r < z.re → DifferentiableAt ℂ f z)
    (b : ∀ z : ℂ, -r < z.re → ‖f z‖ ≤ A) :
    LipschitzOrbit (fun s : ℝ => f s) := by
  have a : 0 ≤ A := (norm_nonneg _).trans (b 0 (by simpa using hr))
  let S := {z : ℂ | 0 ≤ z.re}
  have co : Convex ℝ S := convex_halfSpace_ge reLm.isLinear _
  have hd (z : ℂ) (hz : z ∈ S) := d z ((neg_lt_zero.mpr hr).trans_le hz)
  have bd (z : ℂ) (hz : z ∈ S) : ‖deriv f z‖ ≤ A/(r/2) := by
    have inside (u : ℂ) (hu : u ∈ closedBall z (r/2)) : -r < u.re := by
      rw [mem_closedBall,dist_eq_norm] at hu
      have h := (abs_re_le_norm (u-z)).trans hu
      rw [sub_re,abs_le] at h
      linarith [h.1,show 0 ≤ z.re from hz]
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      ⟨fun u hu => (d u (inside u (ball_subset_closedBall hu))).differentiableWithinAt,
       fun u hu => (d u (inside u (closure_ball_subset_closedBall hu))).continuousAt.continuousWithinAt⟩
      (fun u hu => b u (inside u (sphere_subset_closedBall hu)))
  refine ⟨A/(r/2),by positivity,fun t u ht hu => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  have z := co.norm_image_sub_le_of_norm_deriv_le hd bd
    (show (u:ℂ) ∈ S from hu) (show (t:ℂ) ∈ S from ht)
  rwa [← ofReal_sub,norm_real] at z

def rate (τ : ℝ) := Real.log 2 / τ

theorem rate_pos {τ : ℝ} (h : 0 < τ) : 0 < rate τ :=
  div_pos (Real.log_pos (by norm_num)) h

/-- A single physical scale suffices for the whole family.
The constants and the null set may depend on the family being tested. -/
theorem scaled {F : X → ℝ → ℂ} {τ : ℝ} (ht : 0 < τ)
    (l : ∀ x, LipschitzOrbit (fun t => F x (τ*t)))
    (i : ∀ n j, Integrable (fun x => Increment (fun t => F x (τ*t)) n j ^ 2) μ)
    (b : MeanSquare μ (fun x t => F x (τ*t))) :
    ∀ᵐ x ∂μ, ∃ c : ℂ, ∃ D : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖F x t - c‖ ≤ D * Real.exp (-rate τ * t) := by
  filter_upwards [MeanSquare.ae_decay b i l] with x hx
  obtain ⟨c,D,_,h⟩ := hx
  refine ⟨c,D,fun t ht' => ?_⟩
  have e := h (t/τ) (div_nonneg ht' ht.le)
  rwa [mul_div_cancel₀ _ ht.ne',
    show -Real.log 2 * (t/τ) = -rate τ * t by unfold rate; ring] at e

end
end Theory.WilsonDyadic
