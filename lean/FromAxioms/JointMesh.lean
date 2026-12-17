import FromAxioms.SchwingerGrowth

/-!
# Joint quadrature on expanding tori

Each product of lattice cells has the same volume. On the cells the
representatives converge to the arguments of a continuous compact test.
-/
namespace FromAxioms.JointMesh
open Finset Filter Topology MeasureTheory
open BulkDistribution (Plane point)
open QuarticLattice (Site spacing)
open PlaneMesh (cell)
open BulkTransport (shift)
open SchwingerGrowth (Points)
noncomputable section
variable {k n : ℕ}

def box (j : Fin k → Site n) : Set (Points k) := Set.pi Set.univ fun i => cell (j i)
theorem measurable (j : Fin k → Site n) : MeasurableSet (box j) :=
  MeasurableSet.univ_pi fun i => PlaneMesh.meas (j i)

theorem volume_box (j : Fin k → Site n) :
    volume (box j) = ENNReal.ofReal ((spacing n^2)^k) := by
  rw [box,volume_pi_pi]
  simp only [PlaneMesh.area,prod_const,card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (sq_nonneg _)]

def stair (F : Points k → ℝ) (n : ℕ) (x : Points k) :=
  ∑ j : Fin k → Site n, (box j).indicator (fun _ => F (point ∘ j)) x

theorem only_one (x : Points k) (j : Fin k → Site n) (h : x ∈ box j) :
    (fun i => shift (x i) n) = j := funext fun i => PlaneMesh.unique (h i (Set.mem_univ i))

theorem read (F : Points k → ℝ) (x : Points k) (j : Fin k → Site n) (h : x ∈ box j) :
    stair F n x = F (point ∘ j) := by
  rw [stair,sum_eq_single_of_mem j (mem_univ _),Set.indicator_of_mem h]
  intro i _ ne
  exact Set.indicator_of_notMem (fun p => ne ((only_one x i p).symm.trans (only_one x j h))) _

theorem step_int (F : Points k → ℝ) (j : Fin k → Site n) :
    Integrable ((box j).indicator (fun _ => F (point ∘ j))) volume := by
  rw [integrable_indicator_iff (measurable j)]
  exact integrableOn_const (by rw [volume_box]; exact ENNReal.ofReal_ne_top)

theorem integrate (F : Points k → ℝ) (n : ℕ) :
    (∫ x, stair F n x) = ∑ j : Fin k → Site n, (spacing n^2)^k * F (point ∘ j) := by
  unfold stair
  rw [integral_finsetSum _ (fun j _ => step_int F j)]
  apply sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (measurable j),Measure.real,volume_box,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem near (x : Points k) (j : Fin k → Site n) (h : x ∈ box j) :
    ‖point ∘ j - x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  exact (PlaneMesh.near (h i (Set.mem_univ i))).trans
    (inv_le_one_of_one_le₀ (by simp))

theorem pointwise {F : Points k → ℝ} (c : Continuous F) (x : Points k) :
    Tendsto (fun n => stair F n x) atTop (𝓝 (F x)) := by
  let j (n : ℕ) := fun i => shift (x i) n
  have a : Tendsto (fun n => point ∘ j n) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => PlaneMesh.precise (x i)
  refine ((c.tendsto x).comp a).congr' ?_
  filter_upwards [eventually_all.mpr (fun i => PlaneMesh.eventually_mem (x i))] with n h
  exact (read F x (j n) (fun i _ => h i)).symm

theorem limit {F : Points k → ℝ} (c : Continuous F) (p : HasCompactSupport F) :
    Tendsto (fun n => ∑ j : Fin k → Site n, (spacing n^2)^k * F (point ∘ j))
      atTop (𝓝 (∫ x, F x)) := by
  obtain ⟨r,h⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    ((show IsCompact (tsupport F) from p).isBounded)
  obtain ⟨C,b⟩ := p.exists_bound_of_continuous c
  let K := Metric.closedBall (0 : Points k) (r+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let D := K.indicator (fun _ => C)
  have d : Integrable D volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have nn (x) : 0 ≤ D x := Set.indicator_nonneg (fun y _ => (norm_nonneg _).trans (b y)) _
  simp_rw [← integrate]
  refine tendsto_integral_of_dominated_convergence D (fun n =>
    (integrable_finsetSum _ (fun j _ => step_int (n := n) F j)).aestronglyMeasurable)
    d (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall (pointwise c))
  by_cases a : ∃ j : Fin k → Site n, x ∈ box j
  · obtain ⟨j,hj⟩ := a
    rw [read F x j hj]
    by_cases z : F (point ∘ j) = 0
    · rw [z,norm_zero]; exact nn x
    have m := h (subset_tsupport F (show point ∘ j ∈ Function.support F from z))
    rw [Metric.mem_closedBall,dist_zero_right] at m
    have u : x ∈ K := by
      rw [show K = Metric.closedBall (0:Points k) (r+1) from rfl,
        Metric.mem_closedBall,dist_zero_right]
      have w := norm_sub_le (point ∘ j) (point ∘ j - x)
      rw [sub_sub_cancel] at w
      exact w.trans (add_le_add m (near x j hj))
    rw [show D x = C from Set.indicator_of_mem u _]
    exact b _
  have z : stair F n x = 0 :=
    sum_eq_zero fun j _ => Set.indicator_of_notMem (fun w => a ⟨j,w⟩) _
  rw [z,norm_zero]
  exact nn x

end
end FromAxioms.JointMesh
