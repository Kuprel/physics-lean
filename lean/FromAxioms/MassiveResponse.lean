import FromAxioms.PremiseLinks
import FromAxioms.DerivativeExpansion

/-!
# Eliminating one massive mode

Along a fixed momentum direction, divide the field equation by its common E².
Consider the linear model (M² - E²)Y = M² Lx. Here L is the Maxwell or the
linearized Einstein symbol. Below the pole the equation determines Y uniquely.
It also determines every coefficient of its derivative expansion. This is a
specific model of the corrections, with no prediction of M from symmetry.
-/
namespace FromAxioms.MassiveResponse
open Matrix Forces PremiseLinks DerivativeExpansion
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def linearize [FiniteDimensional ℝ V] (f : V → V)
    (h : ∀ (x y : V) (s : ℝ), f (x + s • y) = f x + s • f y) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := f
    map_add' := fun x y => by simpa using h x y 1
    map_smul' := fun s y => by
      have hz : f 0 = 0 := by simpa using h 0 0 1
      simpa [hz] using h 0 y s }

abbrev Vec := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Vec

def maxwell (k : Vec) : Vec →L[ℝ] Vec :=
  linearize (candidate1 1 (-1) k) fun x y s =>
    funext (candidate1_linear 1 (-1) s k x y)

def gravity (k : Vec) : Tensor →L[ℝ] Tensor :=
  linearize (candidate 1 (-1) 1 (-1) 1 k) fun x y s =>
    funext fun i => funext (candidate_linear 1 (-1) 1 (-1) 1 s k x y i)

theorem maxwell_scale (E : ℝ) (k A : Vec) :
    maxwell (E • k) A = E ^ 2 • maxwell k A :=
  funext (candidate1_two_derivatives 1 (-1) E k A)

theorem gravity_scale (E : ℝ) (k : Vec) (h : Tensor) :
    gravity (E • k) h = E ^ 2 • gravity k h :=
  funext fun i => funext (candidate_two_derivatives 1 (-1) 1 (-1) 1 E k h i)

theorem eliminate {M E : ℝ} (below : E ^ 2 < M ^ 2) (x y : V) :
    (M ^ 2 - E ^ 2) • y = M ^ 2 • x ↔ y = (1 - E ^ 2 / M ^ 2)⁻¹ • x := by
  have hm := (sq_nonneg E).trans_lt below
  have h := sub_pos.mpr below
  have hr : (M ^ 2 - E ^ 2) * (1 - E ^ 2 / M ^ 2)⁻¹ = M ^ 2 := by
    rw [← div_eq_mul_inv, div_eq_iff (sub_pos.mpr ((div_lt_one hm).mpr below)).ne']
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hm.ne']
  rw [← smul_right_inj h.ne' (m₁ := y) (m₂ := (1 - E ^ 2 / M ^ 2)⁻¹ • x),
    smul_smul, hr]

/-- All normalized correction coefficients are L itself. After keeping n
terms the exact tail is q^n/(1-q) times the leading response. -/
theorem expansion [CompleteSpace V] (L : V →L[ℝ] V) (x y : V)
    {M E : ℝ} (below : E ^ 2 < M ^ 2) (model : (M ^ 2 - E ^ 2) • y = M ^ 2 • L x) :
    let q := E ^ 2 / M ^ 2
    HasSum (correction (fun _ => L) q x) (y - L x) ∧
    ‖y - L x‖ ≤ ‖L‖ * ‖x‖ * q / (1 - q) ∧
    ∀ n : ℕ, y - ∑ i ∈ Finset.range n, q ^ i • L x = (q ^ n / (1 - q)) • L x := by
  let q := E ^ 2 / M ^ 2
  have hq : 0 ≤ q := by unfold q; positivity
  have lt : q < 1 := (div_lt_one ((sq_nonneg E).trans_lt below)).mpr below
  have hy : y = (1-q)⁻¹ • L x := (eliminate below _ _).mp model
  have hs : HasSum (correction (fun _ => L) q x) (y - L x) := by
    apply (hasSum_nat_add_iff (f := fun n => q ^ n • L x) 1).mpr
    simpa [hy] using (hasSum_geometric_of_lt_one hq lt).smul_const (L x)
  refine ⟨hs, ?_, ?_⟩
  · have hb := (error_bound (fun _ => L) x (fun _ => le_rfl) hq lt).2
    rwa [hs.tsum_eq] at hb
  · intro n
    change y - ∑ i ∈ Finset.range n, q ^ i • L x = (q ^ n / (1 - q)) • L x
    rw [hy, ← Finset.sum_smul, ← sub_smul]
    congr 1
    rw [eq_div_iff (sub_pos.mpr lt).ne', sub_mul, inv_mul_cancel₀ (sub_pos.mpr lt).ne']
    linarith [geom_sum_mul q n]

/-- A local four-derivative correction is also compatible with both spin-one tests. -/
def higher (k A : Vec) (i : Fin 4) := (1 + ksq k) * candidate1 1 (-1) k A i

theorem passes (k A : Vec) (s : ℝ) :
    (∑ i, sgn i * k i * higher k A i) = 0 ∧ ∀ i, higher k (s • k) i = 0 := by
  constructor
  · have hc := (maxwell_unique 1 (-1)).mpr rfl k A
    unfold higher
    simp_rw [mul_left_comm (sgn _ * k _) (1 + ksq k)]
    rw [← Finset.mul_sum, hc, mul_zero]
  · intro i
    unfold higher
    rw [show candidate1 1 (-1) k (s • k) i = 0 from (maxwell_gauge 1 (-1)).mpr rfl k s i,
      mul_zero]

theorem fails_scaling :
    ¬ ∀ (t : ℝ) (k A : Vec) (i : Fin 4), higher (t • k) A i = t ^ 2 * higher k A i := by
  intro h
  have hf := h 2 ![0,1,0,0] ![0,0,1,0] 2
  norm_num [higher, candidate1, ksq_eq, vec4_2, vec4_3] at hf

end
end FromAxioms.MassiveResponse
