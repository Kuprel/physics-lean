import math.EffectVariance
import math.SchrodingerInteraction

/-!
# Vacuum bounds for ordered products

The factors may be measured at independent times and need not commute.
A sum of single-factor errors controls the vector obtained from the
whole product. The estimate is uniform in all the time coordinates.
-/
namespace Theory.DenseEffect
noncomputable section
set_option autoImplicit false
open SchrodingerMath.Interaction Filter Topology
open scoped InnerProductSpace

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def product (F : Stone.Flow H) (A : I → H →L[ℂ] H) (x : H) : List (ℝ × I) → H
  | [] => x
  | (t,i)::w => rotate F (fun _ => A i) t (product F A x w)

def value (b : I → ℂ) (w : List (ℝ × I)) := (w.map (b ∘ Prod.snd)).prod

def budget (e : I → ℝ) (w : List (ℝ × I)) := (w.map (e ∘ Prod.snd)).sum

variable {F : Stone.Flow H} {A : I → H →L[ℂ] H} {x : H} {b : I → ℂ} {e : I → ℝ}

theorem compare_product {G : Stone.Flow K} {B : I → K →L[ℂ] K}
    (U : H ≃ₗᵢ[ℂ] K) (uf : ∀ t y, U (F.U t y) = G.U t (U y))
    (ua : ∀ i y, U (A i y) = B i (U y)) (w : List (ℝ × I)) :
    U (product F A x w) = product G B (U x) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨t,i⟩
    rw [product, product, rotate_apply, rotate_apply, uf, ua, uf, ih]

theorem value_le (hb : ∀ i, ‖b i‖ ≤ 1) (w : List (ℝ × I)) : ‖value b w‖ ≤ 1 := by
  induction w with
  | nil => simp [value]
  | cons p w ih =>
    change ‖b p.2 * value b w‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hb _) (norm_nonneg _) ih

theorem step_bound (hx : ∀ t, F.U t x = x) {T : H →L[ℂ] H} (h : ‖T‖ ≤ 1)
    {c : ℂ} (hc : ‖c‖ ≤ 1) (d : ℂ) (y : H) (t : ℝ) :
    ‖rotate F (fun _ => T) t y - (d*c) • x‖ ≤ ‖y - c • x‖ + ‖T x - d • x‖ := by
  rw [rotate_apply, ← (F.U t).norm_map, map_sub, ← F.add, add_neg_cancel, F.zero,
    map_smul, hx, mul_comm, mul_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • T x) _).trans (add_le_add ?_ ?_)
  · rw [← map_smul, ← map_sub]
    refine (acts h _).trans ?_
    rw [← (F.U t).norm_map (y - _), map_sub, map_smul, hx]
  · rw [← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem product_bound (hx : ∀ t, F.U t x = x) (ha : ∀ i, ‖A i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (he : ∀ i, ‖A i x - b i • x‖ ≤ e i) (w : List (ℝ × I)) :
    ‖product F A x w - value b w • x‖ ≤ budget e w := by
  induction w with
  | nil => simp [product, value, budget]
  | cons p w ih =>
    rcases p with ⟨t,i⟩
    rw [product]
    change ‖_ - (b i * value b w) • x‖ ≤ e i + budget e w
    rw [add_comm (e i)]
    exact (step_bound hx (ha i) (value_le hb w) (b i) _ t).trans (add_le_add ih (he i))

theorem scalar_error (hx : ‖x‖ = 1) (y : H) (c : ℂ) :
    ‖⟪x,y⟫_ℂ - c‖ ≤ ‖y - c • x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x (y - c • x)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx] at h
  simpa using h

theorem budget_limit (f : ℕ → I → ℝ) (w : List (ℝ × I))
    (h : ∀ p ∈ w, Tendsto (fun n => f n p.2) atTop (𝓝 0)) :
    Tendsto (fun n => budget (f n) w) atTop (𝓝 0) := by
  induction w with
  | nil => simpa only [budget, List.map_nil, List.sum_nil] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  | cons p w ih =>
    have u := (h p (by simp)).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [zero_add] at u
    exact u

end
end Theory.DenseEffect
