import math.LoopGrid

/-!
# Reciprocal spatial and temporal scales

At physical scale q the comparison lengths tend to 1/q and q.
Each resolution j divides both lengths by j.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {X : Type*} {l : Filter X} {d : X → ℕ} {R T q j : ℕ}

def ruler (q d : ℕ) : Size := ⟨d/q,q^2⟩

theorem fine_div (h : Tendsto d l atTop) (p : 0 < q) :
    Tendsto (fun x => d x/q) l atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually (eventually_ge_atTop (n*q))] with a b
  exact (Nat.le_div_iff_mul_le p).mpr b

theorem unit_scale (h : Tendsto d l atTop) (p : 0 < q) :
    approaches l d (fun x => d x/q) (1/(q:ℝ)) :=
  (chunks p).comp h

theorem step_scale (h : Tendsto d l atTop) (p : 0 < q) (a : 0 < j) :
    approaches l d (fun x => d x/q/j) ((1/(j:ℝ))/q) := by
  have v := (chunks a).comp (fine_div h p)
  have z := v.mul ((chunks p).comp h)
  rw [← div_eq_mul_one_div] at z
  apply z.congr'
  filter_upwards [(fine_div h p).eventually (eventually_gt_atTop 0)] with x b
  exact div_mul_div_cancel₀ (by positivity : ((d x/q:ℕ):ℝ) ≠ 0)

theorem scaled_time {s : X → ℕ} {b : ℝ} (p : 0 < q)
    (a : approaches l d s (b/q)) :
    approaches l d (fun x => q^2*s x) (b*q) := by
  have h := a.scale (q^2)
  rwa [Nat.cast_pow,show (q:ℝ)^2*(b/q) = b*q by field_simp] at h

theorem factor_one {u : X → Frame} (h : Tendsto (fun x => (u x).d) l atTop)
    (p : 0 < q) :
    Tendsto (fun x => (u x).factor (ruler q (u x).d)) l (𝓝 1) := by
  have e := (((chunks p).comp h).pow 2).const_mul ((q:ℝ)^2)
  rw [show (q:ℝ)^2*(1/q)^2=1 by field_simp] at e
  have a := e.inv₀ one_ne_zero
  rw [inv_one] at a
  apply a.congr
  intro x
  simp only [Frame.factor,ruler,Nat.cast_pow,Function.comp_apply,div_pow,← mul_div_assoc,inv_div]

structure Large (R T q : ℕ) : Prop where
  width : 0 < R
  scale : 12 ≤ q
  height : 12*q ≤ T

theorem Large.positive (h : Large R T q) : 0 < q := by have := h.scale; omega

theorem Large.center (h : Large R T q) : interiorPoint R T R ∧ interiorPoint R T T := by
  have := h.width
  have := h.scale
  have := h.height
  unfold interiorPoint reachSize
  exact_mod_cast (show (0 < R ∧ R < R+2*T+2) ∧ 0 < T ∧ T < R+2*T+2 by omega)

theorem Large.around (h : Large R T q) {v : ℝ} (a : 0 ≤ v) (b : v ≤ 6) :
    v/q < R ∧ v*q < T ∧
    interiorPoint R T (R - v/q) ∧ interiorPoint R T (R + v/q) ∧
    interiorPoint R T (T - v*q) ∧ interiorPoint R T (T + v*q) := by
  have r : 1 ≤ (R:ℝ) := by exact_mod_cast h.width
  have p : 12 ≤ (q:ℝ) := by exact_mod_cast h.scale
  have m : 12*(q:ℝ) ≤ T := by exact_mod_cast h.height
  have w : v/(q:ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have k : v*q ≤ 6*(q:ℝ) := mul_le_mul_of_nonneg_right b (by positivity)
  have j : 0 ≤ v*q := by positivity
  have s : 0 ≤ v/q := by positivity
  unfold interiorPoint reachSize
  push_cast
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end
end Theory.LoopBounds
