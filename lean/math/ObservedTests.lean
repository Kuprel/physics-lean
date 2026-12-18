import math.ReconstructionInputs
import math.Reconstruction
import math.OperationalProperties

namespace Theory.Reconstruction
noncomputable section
open StateCount ModelOperations Laboratory Symmetries PairTables

variable {F : ℕ → StateCount.System} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V}
  (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)

def Calibrated (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S) : Prop :=
  UnitOnBase (L.tests 2).weight C

omit [FiniteDimensional ℝ V] in
theorem valid_rule (D : Dynamics L) (cal : UnitOnBase (L.tests 2).weight C) (e : V →ᵃ[ℝ] ℝ)
    (he : ∀ a ∈ S, 0 ≤ e a ∧ e a ≤ 1) :
    Set.MapsTo (homog C e) (observed D 2).states (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨t,_,a,ha,eq⟩ := C.image.subset ⟨x,hx.1,rfl⟩
  have hw := cal x hx
  rw [eq] at hw
  change t * 1 = 1 at hw
  rw [mul_one] at hw
  rw [hw,one_smul] at eq
  rw [homog_unit C e eq]
  exact he a ha

open Filter Topology in
/-- Nonnegativity at a fixed vector survives uniform approximation on
normalized preparations. Each vector is a difference of cone elements. -/
theorem nonneg_of_approximation (D : Dynamics L) (approx : OperationalProperties.Approximation (observed D 2))
    (e : Module.Dual ℝ (F 2).Space)
    (valid : Set.MapsTo e (observed D 2).states (Set.Icc 0 1))
    (x : (F 2).Space) (h : ∀ f ∈ (L.tests 2).tests, 0 ≤ f x) : 0 ≤ e x := by
  choose f hf bound using fun n : ℕ => approx e valid (1 / ((n : ℝ) + 1)) (by positivity)
  have onBase (a) (ha : a ∈ Apart.base (L.tests 2).weight) :
      Tendsto (fun n => f n a) atTop (𝓝 (e a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (bound n a ha).trans hn
  have onCone (a) (ha : a ∈ (F 2).cone) :
      Tendsto (fun n => f n a) atTop (𝓝 (e a)) := by
    by_cases az : a = 0
    · simp [az]
    obtain ⟨b,hb,eq⟩ := Apart.normalize (L.tests 2).weight ha az
    rw [eq]
    simp only [map_smul, smul_eq_mul]
    exact (onBase b hb).const_mul _
  obtain ⟨a,ha,b,hb,eq⟩ := (F 2).difference x
  have lim : Tendsto (fun n => f n x) atTop (𝓝 (e x)) := by
    rw [eq]
    simp only [map_sub]
    exact (onCone a ha).sub (onCone b hb)
  exact ge_of_tendsto lim (Eventually.of_forall fun n => h _ (hf n))

omit [FiniteDimensional ℝ V] in
/-- The approximation clause of BitCompleteness and calibration suffice for the
probability inequality. No exact test is needed here. -/
theorem positive_of_approximation (D : Dynamics L) (approx : OperationalProperties.Approximation (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C) : LocalOddsNonneg C (Laboratory.pair L) :=
  Laboratory.positive L C fun e he =>
    nonneg_of_approximation T L D approx _ (valid_rule T L C D cal e he)

omit [FiniteDimensional ℝ V] in
theorem exact_of_available (D : Dynamics L)
    (complete : ∀ e : Module.Dual ℝ (F 2).Space,
      Set.MapsTo e (observed D 2).states (Set.Icc 0 1) → e ∈ (observed D 2).effects)
    (cal : UnitOnBase (L.tests 2).weight C) : Laboratory.ExactBitTests L C :=
  fun e he => complete _ (valid_rule T L C D cal e he)
end
end Theory.Reconstruction
