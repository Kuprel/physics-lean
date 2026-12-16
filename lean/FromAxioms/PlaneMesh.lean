import FromAxioms.GreenLimit

/-!
# Integrating samples on the expanding periodic square

Use half-open mesh cells to compare lattice sums with plane integrals.
The sampling rule can vary with the mesh.
-/
namespace FromAxioms.PlaneMesh
open Filter Topology MeasureTheory Finset QuarticLattice
open MassiveGreen (spacing_pos)
open BulkDistribution (Plane coord point)
open BulkTransport (shift index)
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ}

def strip (i : Axis n) := Set.Ico (coord i) (coord i + spacing n)
def cell (i : Site n) := strip i.1 ×ˢ strip i.2

theorem meas (i : Site n) : MeasurableSet (cell i) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem area (i : Site n) :
    volume (cell i) = ENNReal.ofReal (spacing n ^ 2) := by
  rw [cell,Measure.volume_eq_prod,Measure.prod_prod,strip,strip,Real.volume_Ico,
    Real.volume_Ico,add_sub_cancel_left,add_sub_cancel_left,sq,ENNReal.ofReal_mul (spacing_pos n).le]

theorem identify (a : ℝ) (i : Axis n) :
    a ∈ strip i ↔ ⌊a*((n:ℝ)+1)⌋ = index i := by
  rw [Int.floor_eq_iff,strip,Set.mem_Ico,BulkTransport.location,spacing,← add_one_mul,
    ← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]

theorem unique {i : Site n} {x : Plane} (h : x ∈ cell i) : shift x n = i := by
  apply Prod.ext
  · change ((⌊x.1*((n:ℝ)+1)⌋:ℤ) : Axis n) = i.1
    rw [(identify _ _).mp h.1,BulkTransport.cast]
  change ((⌊x.2*((n:ℝ)+1)⌋:ℤ) : Axis n) = i.2
  rw [(identify _ _).mp h.2,BulkTransport.cast]

theorem covers (a : ℝ) : ∀ᶠ n in atTop, a ∈ strip (BulkTransport.round a n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(|a|+1)))]
    with n hn
  let k := ⌊a*((n:ℝ)+1)⌋
  have r : (k:ℝ)*spacing n ≤ a := by
    rw [spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  have s : a - spacing n < (k:ℝ)*spacing n := by
    have c : a*((n:ℝ)+1) < (k:ℝ)+1 := Int.lt_floor_add_one _
    rw [spacing,← div_eq_mul_inv,lt_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    linarith only [c]
  rw [identify]
  apply Eq.symm
  apply BulkTransport.interior
  have e : spacing n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  change 2*|(k:ℝ)*spacing n| < _
  rw [mul_comm,← lt_div_iff₀ (by norm_num),abs_lt]
  constructor <;> linarith only [s,r,hn,e,neg_le_abs a,le_abs_self a]

theorem eventually_mem (x : Plane) : ∀ᶠ n in atTop, x ∈ cell (shift x n) :=
  (covers x.1).and (covers x.2)

theorem near {i : Site n} {x : Plane} (h : x ∈ cell i) :
    ‖point i - x‖ ≤ spacing n := by
  have aux (a : ℝ) (j : Axis n) (p : a ∈ strip j) : |coord j - a| ≤ spacing n := by
    rw [abs_le]
    constructor <;> linarith only [p.1,p.2,spacing_pos n]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (aux _ _ h.1) (aux _ _ h.2)

theorem precise (x : Plane) : Tendsto (fun n => point (shift x n)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_mem x).mono fun _ h => near h) GreenWaves.mesh

end
end FromAxioms.PlaneMesh

namespace FromAxioms.PlaneMesh
open Filter Topology MeasureTheory Finset QuarticLattice
open BulkDistribution (Plane point)
open BulkTransport (shift)
noncomputable section
variable {n : ℕ}

def stair (F : Site n → ℝ) (x : Plane) :=
  ∑ i, (cell i).indicator (fun _ => F i) x

theorem read (F : Site n → ℝ) {i : Site n} {x : Plane} (h : x ∈ cell i) :
    stair F x = F i := by
  rw [stair,sum_eq_single_of_mem i (mem_univ _),Set.indicator_of_mem h]
  intro j _ ne
  exact Set.indicator_of_notMem (fun p => ne ((unique p).symm.trans (unique h))) _

theorem step_int (F : Site n → ℝ) (i : Site n) :
    Integrable ((cell i).indicator (fun _ => F i)) volume := by
  rw [integrable_indicator_iff (meas i)]
  exact integrableOn_const (by rw [area]; exact ENNReal.ofReal_ne_top)

theorem integrate (F : Site n → ℝ) :
    (∫ x, stair F x) = ∑ i, spacing n^2 * F i := by
  unfold stair
  rw [integral_finsetSum _ (fun i _ => step_int F i)]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (meas i),Measure.real,area,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

def envelope (B : ℝ) (x : Plane) := ((1+‖x‖)^4)⁻¹ * (16*B)

theorem integrable (B : ℝ) : Integrable (envelope B) volume := by
  have p : (Module.finrank ℝ Plane : ℝ) < ((4:ℕ):ℝ) := by
    norm_num [Plane,Module.finrank_prod]
  have e := (integrable_one_add_norm (μ := volume) p).mul_const (16*B)
  have r (x : Plane) : (1+‖x‖) ^ (-((4:ℕ):ℝ)) = ((1+‖x‖) ^ ((4:ℕ):ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) _
  simp_rw [r,Real.rpow_natCast] at e
  exact e

theorem estimate {B : ℝ} (b : 0 ≤ B) (F : Site n → ℝ)
    (h : ∀ i, (1+‖point i‖)^4 * |F i| ≤ B) (x : Plane) :
    ‖stair F x‖ ≤ envelope B x := by
  rw [envelope,le_inv_mul_iff₀ (by positivity)]
  by_cases a : ∃ i : Site n, x ∈ cell i
  · obtain ⟨i,hi⟩ := a
    rw [read F hi,Real.norm_eq_abs]
    have e : spacing n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have p : 1+‖x‖ ≤ 2*(1+‖point i‖) := by
      have r := norm_sub_le (point i) (point i - x)
      rw [sub_sub_cancel] at r
      linarith only [e,r,near hi,norm_nonneg (point i)]
    calc
      _ ≤ (2*(1+‖point i‖))^4 * |F i| := by gcongr
      _ = 16 * ((1+‖point i‖)^4 * |F i|) := by ring
      _ ≤ _ := by gcongr; apply h
  have z : stair F x = 0 :=
    sum_eq_zero fun i _ => Set.indicator_of_notMem (fun w => a ⟨i,w⟩) _
  rw [z,norm_zero,mul_zero]
  positivity

theorem limit {F : ∀ n, Site n → ℝ} {g : Plane → ℝ} {B : ℝ} (b : 0 ≤ B)
    (h : ∀ n i, (1+‖point i‖)^4 * |F n i| ≤ B)
    (v : ∀ x, Tendsto (fun n => F n (shift x n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∑ i, spacing n ^ 2 * F n i) atTop (𝓝 (∫ x, g x)) := by
  simp_rw [← integrate]
  refine tendsto_integral_of_dominated_convergence (envelope B)
    (fun n => (integrable_finsetSum _ (fun i _ => step_int (F n) i)).aestronglyMeasurable)
    (integrable B) (fun n => Eventually.of_forall (estimate b (F n) (h n))) ?_
  exact Eventually.of_forall fun x => (v x).congr'
    ((eventually_mem x).mono fun n hi => (read (F n) hi).symm)

end
end FromAxioms.PlaneMesh
