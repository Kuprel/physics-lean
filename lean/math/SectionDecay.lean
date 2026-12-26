import math.SliceSmooth
import math.PlaneMesh

/-!
# Rapid decrease of time-dependent spatial profiles

A single continuous seminorm of each spacetime test pays for its two
spatial weights and any desired power of the full vector of times.
The estimates also cover the empty product.
-/
namespace Theory.SectionDecay
open MeasureTheory Filter Topology Finset
open BulkDistribution (Test Plane)
open SliceMaps (Spatial restrict)
noncomputable section

abbrev Times (k : ℕ) := Fin k → ℝ
abbrev Tests (k : ℕ) := Fin k → Test
abbrev Profiles (k : ℕ) := Fin k → Spatial

variable {k : ℕ}
def q (t : Times k) (F : Tests k) : Profiles k := fun i => restrict (t i) (F i)

theorem joint : Continuous (fun p : Times k × Tests k => q p.1 p.2) :=
  continuous_pi fun i => SliceMaps.continuous.comp (f := fun p : Times k × Tests k => (p.1 i,p.2 i))
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

def cost (d : ℕ) (f : Test) := SchwartzMoves.cost (d+2) 0 f
theorem cost_nonneg (d : ℕ) (f : Test) : 0 ≤ cost d f := SchwartzMoves.pos _ _ _

theorem continuous_cost (d : ℕ) : Continuous (cost d) := by
  have h : Continuous fun f : Test =>
      (Finset.Iic (d+2,0)).sup (schwartzSeminormFamily ℝ Plane ℝ) f :=
    Seminorm.continuous_finsetSup fun i _ =>
      (schwartz_withSeminorms ℝ Plane ℝ).continuous_seminorm i
  unfold cost SchwartzMoves.cost
  exact continuous_const.mul h

theorem decay (d : ℕ) (s : ℝ) (f : Test) :
    (1+‖s‖)^d * ‖restrict s f‖ ≤ cost d f := by
  rw [← le_div_iff₀' (by positivity)]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  rw [le_div_iff₀' (by positivity)]
  change _ * ‖(1+|x|)^2 * f (s,x)‖ ≤ _
  have a := SchwartzMoves.weight (d+2) 0 f (s,x)
  rw [norm_iteratedFDeriv_zero,pow_add,Prod.norm_def] at a
  rw [norm_mul,Real.norm_eq_abs ((1+|x|)^2),abs_of_nonneg (sq_nonneg _),← mul_assoc,
    ← Real.norm_eq_abs x]
  refine le_trans ?_ a
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

def budget (d : ℕ) (F : Tests k) := ∏ i, cost d (F i)
theorem budget_nonneg (d : ℕ) (F : Tests k) : 0 ≤ budget d F :=
  prod_nonneg fun _ _ => cost_nonneg _ _

theorem continuous_budget (d : ℕ) : Continuous (budget (k := k) d) :=
  continuous_finsetProd _ fun i _ => (continuous_cost d).comp (continuous_apply i)

theorem vector (t : Times k) : 1+‖t‖ ≤ ∏ i, (1+‖t i‖) := by
  let a (i : Fin k) := 1+‖t i‖
  have b (i : Fin k) : 1 ≤ a i := le_add_of_nonneg_right (norm_nonneg _)
  have p : 1 ≤ ∏ i, a i := one_le_prod₀ fun i _ => b i
  rw [add_comm,← le_sub_iff_add_le]
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr p)).mpr fun i => ?_
  rw [le_sub_iff_add_le,add_comm]
  change a i ≤ ∏ j, a j
  rw [← prod_erase_mul _ _ (mem_univ i)]
  exact le_mul_of_one_le_left (zero_le_one.trans (b i)) (one_le_prod₀ fun j _ => b j)

theorem product (d : ℕ) (t : Times k) (F : Tests k) :
    (1+‖t‖)^d * ∏ i, ‖q t F i‖ ≤ budget d F := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (vector t) d)
    (prod_nonneg fun i _ => norm_nonneg (q t F i))).trans ?_
  rw [← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => decay d (t i) (F i))

def tail (t : Times k) := ((1+‖t‖)^(k+1))⁻¹

theorem tail_nonneg (t : Times k) : 0 ≤ tail t := by unfold tail; positivity

theorem integrable : Integrable (tail (k := k)) volume := by
  have p : (Module.finrank ℝ (Times k) : ℝ) < ((k+1:ℕ):ℝ) := by
    simp [Times]
  have e := integrable_one_add_norm (μ := volume) p
  have r (t : Times k) : (1+‖t‖)^(-((k+1:ℕ):ℝ)) = ((1+‖t‖)^((k+1:ℕ):ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) _
  simp_rw [r,Real.rpow_natCast] at e
  exact e

theorem shift (t a : Times k) : 1+‖t‖ ≤ (1+‖a‖)*(1+‖t-a‖) := by
  linarith only [norm_le_norm_sub_add t a,mul_nonneg (norm_nonneg a) (norm_nonneg (t-a))]

theorem majorant (d : ℕ) (t a : Times k) (F : Tests k) :
    (1+‖t‖)^d * ∏ i, ‖q (t-a) F i‖ ≤
    tail t * ((1+‖a‖)^(d+(k+1)) * budget (d+(k+1)) F) := by
  rw [tail,le_inv_mul_iff₀ (by positivity),← mul_assoc, mul_comm ((1+‖t‖)^(k+1)),← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (shift t a) _)
    (prod_nonneg fun i _ => norm_nonneg (q (t-a) F i))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (product _ _ _) (by positivity)

end
end Theory.SectionDecay
